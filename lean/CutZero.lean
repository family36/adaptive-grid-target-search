import CutWords
import R0067.Crossings

/-! The case where the path stays inside a single block. -/

open R0067
namespace Cutoff

variable {n N R K : ℕ}

/-- Empty crossing list forces every visited point into the initial block. -/
private theorem same_block {b : Cell N → Fin R} {u : Cell N} {p : List (Cell N)}
    (he : crossings b u p = []) (v : Cell N) (hv : v ∈ p) : b v = b u := by
  induction p generalizing u with
  | nil => contradiction
  | cons x p ih =>
    simp only [crossings, Segment.edges, List.filter_cons] at he
    have h : b u = b x := by
      by_contra h
      simp [h] at he
    rw [h]
    rcases List.mem_cons.mp hv with rfl | hv
    · rfl
    · exact ih (u := x) (by simpa [crossings, h] using he) hv

private def mark (start i : Fin R) : Option (Fin 128) :=
  some (if i = start then 0 else 1)

/-- Charge a change to an adjacent occurrence of the marked index. -/
private theorem mark_tail (start x : Fin R) (l : List (Fin R)) :
    switches (mark start x :: l.map (mark start)) ≤
      (if x = start then 1 else 0) + 2 * l.count start := by
  induction l generalizing x with
  | nil => simp [switches]
  | cons y l ih =>
    specialize ih y
    rw [List.map_cons, switches, List.count_cons]
    by_cases hx : x = start <;> by_cases hy : y = start <;>
      simp [mark, hx, hy] at ih ⊢ <;> omega

private theorem mark_bound (start : Fin R) :
    switches (List.ofFn (mark start)) ≤ 2 := by
  rw [List.ofFn_eq_map]
  have h := List.nodup_iff_count_le_one.mp (List.nodup_finRange R) start
  generalize List.finRange R = l at h ⊢
  cases l with
  | nil => simp [switches]
  | cons x l =>
    rw [List.map_cons]
    apply (mark_tail start x l).trans
    by_cases hx : x = start <;> simp [hx] at h ⊢ <;> omega

private theorem constant_bound (K : ℕ) :
    switches (List.ofFn (fun _ : Fin K => (0 : Fin 128))) = 0 := by
  rw [List.ofFn_const]
  induction K with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.replicate_succ, List.replicate_succ, switches, ite_eq_left rfl, Nat.zero_add]
      exact ih

/-- Colour the starting block with 0 and every other block with 1.
Only the region for 0 is needed, so truncation of any other region is harmless. -/
theorem describe_zero (b : Cell N → Fin R) (e : Cell n → Cell N)
    (u : Cell N) (p : List (Cell N)) (xs : Fin K → Cell n)
    (hk : 2 ^ 56 ≤ K)
    (hf : ∀ i, K * (Finset.univ.filter fun x => b (e x) = i).card ≤ n ^ 2)
    (hsub : (List.ofFn (fun j => e (xs j))).Sublist p)
    (he : crossings b u p = []) : Describes (fun x => b (e x)) xs := by
  refine ⟨mark (b u), fun _ => 0, ?_, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left 1024 (mark_bound (b u))).trans (by omega)
  · rw [constant_bound, Nat.mul_zero]
    exact Nat.zero_le _
  · have hr : region (fun x => b (e x)) (mark (b u)) 0 =
        Finset.univ.filter fun x => b (e x) = b u := by
      ext x
      by_cases hx : b (e x) = b u <;> simp [region, mark, hx]
    intro j
    rw [safe, hr, ite_eq_left ((Nat.mul_le_mul_right _ (show 8 ≤ K by omega)).trans (hf _))]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      same_block he _ (hsub.subset (List.mem_ofFn.mpr ⟨j, rfl⟩))⟩

end Cutoff
