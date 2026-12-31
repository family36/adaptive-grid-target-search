import CutWords
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/-! G3. The spatial word and its regions for a connected family of cell boundaries. -/

open R0067
namespace Cutoff

/-- The same union bound counts cells incident to the separator and then points
in exceptional cells. The multiplier lets us use the fiber bound without division. -/
private theorem scaled_union_card {ι α : Type} [DecidableEq α] {k m : ℕ}
    (s : Finset ι) (f : ι → Finset α) (hf : ∀ i, k * (f i).card ≤ m) :
    k * (s.biUnion f).card ≤ s.card * m := by
  refine (Nat.mul_le_mul_left k Finset.card_biUnion_le).trans ?_
  rw [Finset.mul_sum]
  simpa only [smul_eq_mul] using
    Finset.sum_le_card_nsmul s (fun i => k * (f i).card) m (fun i _ => hf i)

/-- A walk avoiding the separator preserves color. -/
private theorem walk_color {V : Type} {G : SimpleGraph V} {Z : Finset V}
    {c : V → Fin 128} (hc : ∀ x y, x ∉ Z → y ∉ Z → G.Adj x y → c x = c y)
    {u v : V} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∉ Z) : c u = c v := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    have hq : ∀ z ∈ q.support, z ∉ Z :=
      fun z hz => hp z (q.support_subset_support_cons h hz)
    exact (hc _ _ (hp _ (by simp)) (hq _ q.start_mem_support) h).trans (ih hq)

/-- Each change uses an exceptional endpoint. In the induction, reserve one
extra unit if the first position could be such an endpoint for a preceding edge. -/
private theorem switches_with_head {r : ℕ} (w : Fin (r+1) → Option (Fin 128))
    (h : ∀ i j, i.val + 1 = j.val → w i = none ∨ w j = none ∨ w i = w j) :
    switches (List.ofFn w) + (if w 0 = none then 1 else 0) ≤
      2 * ∑ i, if w i = none then 1 else 0 := by
  induction r with
  | zero =>
    rw [Fin.sum_univ_succ]
    by_cases hw : w 0 = none <;> simp [List.ofFn_succ, switches, hw]
  | succ r ih =>
    let t : Fin (r+1) → Option (Fin 128) := fun i => w i.succ
    have ht := ih t (fun i j hij => h i.succ j.succ (by simp [hij]))
    have hh : w 0 = none ∨ t 0 = none ∨ w 0 = t 0 := h 0 (Fin.succ 0) rfl
    have he : (if w 0 = t 0 then 0 else 1) ≤
        (if w 0 = none then 1 else 0) + (if t 0 = none then 1 else 0) := by
      split
      · exact Nat.zero_le _
      · rename_i hne
        rcases hh with h₀ | h₁ | heq
        · rw [ite_eq_left h₀]
          omega
        · rw [ite_eq_left h₁]
          omega
        · contradiction
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    change switches (w 0 :: List.ofFn t) + (if w 0 = none then 1 else 0) ≤
      2 * ((if w 0 = none then 1 else 0) + ∑ i, if t i = none then 1 else 0)
    rw [List.ofFn_succ] at ht ⊢
    rw [switches]
    omega

private theorem switches_exceptional {R : ℕ} (w : Fin R → Option (Fin 128))
    (h : ∀ i j, i.val + 1 = j.val → w i = none ∨ w j = none ∨ w i = w j) :
    switches (List.ofFn w) ≤ 2 * (Finset.univ.filter fun i => w i = none).card := by
  cases R with
  | zero => simp [switches]
  | succ r =>
    rw [Finset.card_filter]
    exact (Nat.le_add_right _ _).trans (switches_with_head w h)

/-- Mark the starting cell and all cells incident to the separator. On every
other cell the anchor color extends to the entire boundary. -/
theorem spatial {n R K : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (bd : Fin R → Finset V) (a : Fin R → V)
    (f : Cell n → Fin R) (start : Fin R) (Z : Finset V) (c : V → Fin 128)
    (hk : 2^56 ≤ K) (hz : 2^15 * Z.card < K)
    (hf : ∀ i, K * (Finset.univ.filter fun x => f x = i).card ≤ n^2)
    (ha : ∀ i, a i ∈ bd i)
    (hconnect : ∀ i, ∀ x y, x ∈ bd i → y ∈ bd i →
      ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ bd i)
    (htouch : ∀ i j : Fin R, i.val + 1 = j.val → ∃ v ∈ bd i, v ∈ bd j)
    (hdeg : ∀ v, (Finset.univ.filter fun i => v ∈ bd i).card ≤ 4)
    (hc : ∀ x y, x ∉ Z → y ∉ Z → G.Adj x y → c x = c y)
    (hm : ∀ j, 16 * (Finset.univ.filter fun x =>
      a (f x) ∉ Z ∧ c (a (f x)) = j).card ≤ n^2) :
    ∃ w : Fin R → Option (Fin 128), w start = none ∧
      1024 * switches (List.ofFn w) ≤ K ∧
      (∀ j, 8 * (region f w j).card ≤ n^2) ∧
      ∀ i v, v ∈ bd i → ∀ j, w i = some j → v ∉ Z ∧ c v = j := by
  let incident (v : V) := Finset.univ.filter fun i => v ∈ bd i
  let E := insert start (Z.biUnion incident)
  have hE : 4096 * E.card ≤ K := by
    have hinc : (Z.biUnion incident).card ≤ Z.card * 4 := by
      simpa only [one_mul] using scaled_union_card (k := 1) (m := 4) Z incident
        (fun v => by simpa only [one_mul] using hdeg v)
    have he : E.card ≤ (Z.biUnion incident).card + 1 := Finset.card_insert_le _ _
    omega
  let w : Fin R → Option (Fin 128) := fun i => if i ∈ E then none else some (c (a i))
  have hnone (i) : w i = none ↔ i ∈ E := by simp [w]
  have hb : ∀ i v, v ∈ bd i → ∀ j, w i = some j → v ∉ Z ∧ c v = j := by
    intro i v hv j hj
    have hi : i ∉ E := fun hi => by simp [w, hi] at hj
    have havoid : ∀ z ∈ bd i, z ∉ Z := by
      intro z hz hZ
      exact hi (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨z, hZ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩))
    obtain ⟨p, hp⟩ := hconnect i v (a i) hv (ha i)
    have heq : c v = c (a i) := walk_color hc p (fun z hz => havoid z (hp z hz))
    exact ⟨havoid v hv, heq.trans (by simpa [w, hi] using hj)⟩
  refine ⟨w, (hnone start).mpr (Finset.mem_insert_self _ _), ?_, ?_, hb⟩
  · have hpair : ∀ i j : Fin R, i.val + 1 = j.val →
        w i = none ∨ w j = none ∨ w i = w j := by
      intro i j hij
      obtain ⟨v, hvi, hvj⟩ := htouch i j hij
      cases hi : w i with
      | none => exact .inl rfl
      | some x =>
        cases hj : w j with
        | none => exact .inr (.inl rfl)
        | some y =>
          exact .inr (.inr (congrArg some ((hb i v hvi x hi).2.symm.trans (hb j v hvj y hj).2)))
    have heq : (Finset.univ.filter fun i => w i = none) = E := by
      ext i
      simp [hnone]
    have hs := switches_exceptional w hpair
    rw [heq] at hs
    omega
  · intro j
    let fiber (i : Fin R) := Finset.univ.filter fun x => f x = i
    let X := E.biUnion fiber
    have hx : 16 * X.card ≤ n^2 := by
      apply Nat.le_of_mul_le_mul_left (c := K) _ (by omega)
      calc
        K * (16 * X.card) = 16 * (K * X.card) := Nat.mul_left_comm _ _ _
        _ ≤ 16 * (E.card * n^2) := Nat.mul_le_mul_left _ (scaled_union_card E fiber hf)
        _ = 16 * E.card * n^2 := (Nat.mul_assoc _ _ _).symm
        _ ≤ K * n^2 := Nat.mul_le_mul_right _ (by omega)
    let Y := Finset.univ.filter fun x => a (f x) ∉ Z ∧ c (a (f x)) = j
    have hy : 16 * Y.card ≤ n^2 := hm j
    have hsub : region f w j ⊆ X ∪ Y := by
      intro x hx'
      apply Finset.mem_union.mpr
      rcases (Finset.mem_filter.mp hx').2 with h | h
      · exact .inl (Finset.mem_biUnion.mpr ⟨f x, (hnone _).mp h,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
      · exact .inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb _ _ (ha _) _ h⟩)
    have hr := (Finset.card_le_card hsub).trans (Finset.card_union_le X Y)
    omega

end Cutoff
