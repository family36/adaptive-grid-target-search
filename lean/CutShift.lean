import CutSize
import R0067.Crossings

/-!
# The shifted grid and the average crossing count

Add a shift to each coordinate and work in the larger square of side `d * b`.
The induced partition on the original board may truncate a strip at either
end. The shift parameter is the negative of the grid offset modulo `b`.
-/

open R0067 R0067.Partition

namespace Cutoff.Size

noncomputable section

variable {n K b d : ℕ}

@[instance_reducible] def scale (h : Size n K b d) : R0067.Scale (d * b) :=
  ⟨d, h.dp, Nat.le_mul_of_pos_right d h.bp⟩

def move (h : Size n K b d) (s : Cell b) (x : Cell n) : Cell (d * b) :=
  (⟨x.1.val + s.1.val, (Nat.add_lt_add x.1.isLt s.1.isLt).trans_le h.fits⟩,
   ⟨x.2.val + s.2.val, (Nat.add_lt_add x.2.isLt s.2.isLt).trans_le h.fits⟩)

def tile (h : Size n K b d) (s : Cell b) (x : Cell n) : Fin (d ^ 2) :=
  letI := h.scale
  block h.large (h.move s x)

theorem move_inj (h : Size n K b d) (s : Cell b) : Function.Injective (h.move s) := by
  intro x y he
  simp only [move, Prod.mk.injEq, Fin.ext_iff] at he
  exact Prod.ext (Fin.ext (Nat.add_right_cancel he.1)) (Fin.ext (Nat.add_right_cancel he.2))

theorem move_adj (h : Size n K b d) (s : Cell b) {x y : Cell n} :
    Adj x y → Adj (h.move s x) (h.move s y) := by
  simp only [Adj, Nat.dist, move]
  omega

theorem cut_mul (h : Size n K b d) (i : ℕ) : @cut (d * b) h.scale i = i * b := by
  change i * (d * b / d) + min i (d * b % d) = _
  simp [Nat.mul_div_cancel_left b h.dp]

theorem width_eq (h : Size n K b d) (i : ℕ) : @width (d * b) h.scale i = b := by
  change d * b / d + (if i < d * b % d then 1 else 0) = _
  simp [Nat.mul_div_cancel_left b h.dp]

theorem piece_div (h : Size n K b d) (t : Fin (d * b)) :
    (@piece (d * b) h.scale h.large t).val = t.val / b := by
  let _ := h.scale
  obtain ⟨lo, hi⟩ := piece_bounds h.large t
  rw [h.cut_mul] at lo hi
  exact (Nat.div_eq_of_lt_le lo hi).symm

/-- Undoing the spatial numbering gives the two ordinary quotient coordinates. -/
theorem tile_coords (h : Size n K b d) (s : Cell b) (x : Cell n) :
    (((snake d).symm (h.tile s x)).1.val, ((snake d).symm (h.tile s x)).2.val) =
      ((x.1.val + s.1.val) / b, (x.2.val + s.2.val) / b) := by
  let _ := h.scale
  have he : (snake d).symm (h.tile s x) =
      (piece h.large (h.move s x).1, piece h.large (h.move s x).2) :=
    block_coords h.large (h.move s x)
  rw [he]
  exact Prod.ext (h.piece_div _) (h.piece_div _)

theorem tile_eq_iff (h : Size n K b d) (s : Cell b) (x y : Cell n) :
    h.tile s x = h.tile s y ↔
      (x.1.val + s.1.val) / b = (y.1.val + s.1.val) / b ∧
      (x.2.val + s.2.val) / b = (y.2.val + s.2.val) / b := by
  rw [← (snake d).symm.injective.eq_iff, Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]
  have hx := h.tile_coords s x
  have hy := h.tile_coords s y
  rw [Prod.mk.injEq] at hx hy
  rw [hx.1, hx.2, hy.1, hy.2]

/-- A truncated tile injects into its entire ambient block. -/
theorem fiber (h : Size n K b d) (s : Cell b) (i : Fin (d ^ 2)) :
    K * (Finset.univ.filter fun x => h.tile s x = i).card ≤ n ^ 2 := by
  let _ := h.scale
  let i' : Fin (m (d * b) ^ 2) := i
  have hc := block_card h.large i'
  rw [h.width_eq, h.width_eq, ← sq] at hc
  refine le_trans (Nat.mul_le_mul_left K ?_) h.area
  rw [← hc]
  refine Finset.card_le_card_of_injOn (h.move s) ?_ (h.move_inj s).injOn
  exact fun _ hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩

/-- The upper endpoint of a unit step becomes a grid cut for exactly one shift. -/
private theorem shift_step (hb : 0 < b) (a : ℕ) :
    ∃ r : Fin b, ∀ t : Fin b, (a + t.val) / b ≠ (a + 1 + t.val) / b ↔ t = r := by
  let _ : NeZero b := ⟨hb.ne'⟩
  let v : Fin b := ⟨(a + 1) % b, Nat.mod_lt _ hb⟩
  refine ⟨-v, fun t => ?_⟩
  have hd : b ∣ a + t.val + 1 ↔ v + t = 0 := by
    rw [Fin.ext_iff, Fin.val_add, Fin.val_zero,
      Nat.dvd_iff_mod_eq_zero, Nat.add_right_comm a t.val 1]
    rw [Nat.add_mod (a + 1) t.val, Nat.mod_eq_of_lt t.isLt]
  have hw : v + t = 0 ↔ t = -v :=
    ⟨eq_neg_of_add_eq_zero_right, by rintro rfl; simp⟩
  rw [← hw, ← hd, Nat.add_right_comm a 1 t.val, Nat.succ_div]
  by_cases hdiv : b ∣ a + t.val + 1 <;> simp [hdiv]

private theorem shift_unit (hb : 0 < b) {i j : ℕ} (he : Nat.dist i j = 1) :
    ∃ r : Fin b, ∀ t : Fin b, (i + t.val) / b ≠ (j + t.val) / b ↔ t = r := by
  unfold Nat.dist at he
  rcases (show j = i + 1 ∨ i = j + 1 by omega) with rfl | rfl
  · exact shift_step hb i
  · obtain ⟨r, hr⟩ := shift_step hb j
    exact ⟨r, fun t => ne_comm.trans (hr t)⟩

/-- Exactly `b` of the `b ^ 2` shifts separate the two endpoints of any edge. -/
theorem edge_sum (h : Size n K b d) {x y : Cell n} (he : Adj x y) :
    (∑ s : Cell b, if h.tile s x ≠ h.tile s y then 1 else 0) = b := by
  unfold Adj at he
  rcases (show (Nat.dist x.1.val y.1.val = 1 ∧ x.2.val = y.2.val) ∨
      (Nat.dist x.2.val y.2.val = 1 ∧ x.1.val = y.1.val) by
        unfold Nat.dist at *
        omega) with ⟨ha, hz⟩ | ⟨ha, hz⟩
  · obtain ⟨r, hr⟩ := shift_unit h.bp ha
    have hs : ∀ s : Cell b, h.tile s x ≠ h.tile s y ↔ s.1 = r := by
      intro s
      simpa only [Ne, h.tile_eq_iff, hz, eq_self, and_true] using hr s.1
    rw [Fintype.sum_prod_type]
    simp [hs, -Finset.sum_boole]
  · obtain ⟨r, hr⟩ := shift_unit h.bp ha
    have hs : ∀ s : Cell b, h.tile s x ≠ h.tile s y ↔ s.2 = r := by
      intro s
      simpa only [Ne, h.tile_eq_iff, hz, eq_self, true_and] using hr s.2
    rw [Fintype.sum_prod_type]
    simp [hs, -Finset.sum_boole]

private theorem crossings_cons {R : ℕ} (f : Cell n → Fin R) (u v : Cell n)
    (p : List (Cell n)) :
    (crossings f u (v :: p)).length =
      (crossings f v p).length + (if f u ≠ f v then 1 else 0) := by
  by_cases he : f u = f v <;> simp [crossings, Segment.edges, he]

/-- Sum over the shifts only. This counts edge occurrences in order, so even a
path with repeated edges obeys the same identity. -/
theorem crossings_sum (h : Size n K b d) (u : Cell n) (p : List (Cell n))
    (hc : (u :: p).IsChain Adj) :
    (∑ s : Cell b, (crossings (h.tile s) u p).length) = p.length * b := by
  induction p generalizing u with
  | nil => simp [crossings, Segment.edges]
  | cons v p ih =>
    obtain ⟨he, hp⟩ := List.isChain_cons_cons.mp hc
    simp only [crossings_cons, Finset.sum_add_distrib, h.edge_sum he, ih v hp,
      List.length_cons, Nat.add_mul, one_mul]

/-- At least half of the shifts satisfy the threshold, with equality allowed. -/
theorem many (h : Size n K b d) (u : Cell n) (p : List (Cell n))
    (hc : (u :: p).IsChain Adj) (hl : 2 ^ 51 * p.length ≤ b * K ^ 2) :
    b ^ 2 ≤ 2 * (Finset.univ.filter fun s : Cell b =>
      2 ^ 50 * (crossings (h.tile s) u p).length ≤ K ^ 2).card := by
  let w := fun s : Cell b => 2 ^ 50 * (crossings (h.tile s) u p).length
  let good := fun s => w s ≤ K ^ 2
  let bad := Finset.univ.filter fun s => ¬good s
  have hk : 0 < K := by have := h.cells; omega
  have hsum : K ^ 2 * bad.card ≤ 2 ^ 50 * (p.length * b) := by
    calc
      _ = ∑ _s ∈ bad, K ^ 2 := by simp [mul_comm]
      _ ≤ ∑ s ∈ bad, w s := by
        refine Finset.sum_le_sum fun s hs => ?_
        exact (lt_of_not_ge (Finset.mem_filter.mp hs).2).le
      _ ≤ ∑ s : Cell b, w s := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = _ := by rw [← h.crossings_sum u p hc, Finset.mul_sum]
  have hbad : 2 * bad.card ≤ b ^ 2 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hk 2)
    calc
      2 * bad.card * K ^ 2 = 2 * (K ^ 2 * bad.card) := by ac_rfl
      _ ≤ 2 * (2 ^ 50 * (p.length * b)) := Nat.mul_le_mul_left 2 hsum
      _ = 2 ^ 51 * p.length * b := by ring
      _ ≤ b * K ^ 2 * b := Nat.mul_le_mul_right b hl
      _ = b ^ 2 * K ^ 2 := by ring
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ) good
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← sq] at hcard
  change (Finset.univ.filter good).card + bad.card = b ^ 2 at hcard
  change b ^ 2 ≤ 2 * (Finset.univ.filter good).card
  omega

end
end Cutoff.Size
