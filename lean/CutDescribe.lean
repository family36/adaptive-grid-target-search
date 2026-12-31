import CutZero
import CutSep
import R0067.ActualPlane
import CutSpace
import CutTime

/-! G2–G3. Convert a good partition of the path to a pair of short descriptions. -/

open R0067 R0067.Compressed R0067.Partition
namespace Cutoff

/-- After scaling by `2^52`, corners and endpoints cost at most `K^2`
and boundary crossings cost at most `4*K^2`. -/
private theorem vertex_budget {N d K : ℕ} {es : List (Edge N)}
    (hd : es.Nodup) (hk : 2^56 ≤ K) (hnum : (d+1)^2+2 ≤ 16*K)
    (hcross : 2^50 * es.length ≤ K^2) :
    2^52 * Fintype.card (V d es) ≤ 5*K^2 := by
  rw [card_V _ hd]
  have hsq : 2^56 * K ≤ K^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ hk
  omega

/-- Charge one unit of area per original board point to the lower corner of
its block. The separator is used only if the path crosses a block boundary. -/
theorem describe {n N K : ℕ} [Scale N] (hn : 2^40 ≤ N)
    (e : Cell n → Cell N) (u : Cell N) (p : List (Cell N)) (xs : Fin K → Cell n)
    (hk : 2^56 ≤ K) (hnum : (m N+1)^2+2 ≤ 16*K)
    (hf : ∀ i, K * (Finset.univ.filter fun x => block hn (e x) = i).card ≤ n^2)
    (hc : (u::p).IsChain Adj) (hd : (u::p).Nodup)
    (hsub : (List.ofFn (fun j => e (xs j))).Sublist p)
    (hcross : 2^50 * (crossings (block hn) u p).length ≤ K^2) :
    Describes (fun x => block hn (e x)) xs := by
  by_cases he : crossings (block hn) u p = []
  · exact describe_zero (block hn) e u p xs hk hf hsub he
  let es := crossings (block hn) u p
  let a : Fin (m N ^ 2) → V (m N) es := fun i => .inl (base ((snake (m N)).symm i))
  have ha (i) : a i ∈ boundary (coarse hn) es i := by
    simp [a, Incident, CornerOf, base]
  have hnd : es.Nodup := crossings_nodup hd
  obtain ⟨rot, hp⟩ := actual_plane hn hc hd he
  obtain ⟨Z, c, hz, hcolor, hm⟩ :=
    separate hp (fun x => a (block hn (e x))) hk (vertex_budget hnd hk hnum hcross)
  have hcard : Fintype.card (Cell n) = n^2 := by simp [Cell, sq]
  rw [hcard] at hm
  obtain ⟨w, hw, hwlen, harea, hb⟩ :=
    spatial (G := actual hn u p) (boundary (coarse hn) es) a (fun x => block hn (e x))
      (block hn u) Z c hk hz hf ha
      (boundary_connected hnd (adjacent_blocks hn hc)) (touch _ _) (degree _) hcolor hm
  have hs (x) : snake (m N) (coarse hn x) = block hn x :=
    (snake (m N)).apply_symm_apply _
  have hes : es = crossings (fun x => snake (m N) (coarse hn x)) u p := by
    simp only [hs, es]
  have hstart : w (snake (m N) (coarse hn u)) = none := (congrArg w (hs u)).trans hw
  obtain ⟨t, htlen, ht⟩ := temporal (coarse hn) u p (fun j => e (xs j)) w hes Z c hd hsub
    hz hstart hcolor hb
  refine ⟨w, t, hwlen, htlen, fun j => ?_⟩
  rw [safe, ite_eq_left (harea _)]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [hs] using ht j⟩

end Cutoff
