import R0067.SidesOrder

/-!
# Straight unit lattice walks along the coarse grid

Each walk visits exactly the lattice points in its coordinate interval.
Two intervals on the same line that contain the same nonvertex have equal
endpoints, since an endpoint cannot lie strictly inside the other interval.
-/

namespace R0067.Compressed.SideArc

open Plane Partition

variable {n : ℕ} [Scale n] {α : Type} {φ : α → Pt} {a b c d : α} {l k : List Pt}

structure Straight (n : ℕ) [Scale n] (φ : α → Pt) (a b : α) (l : List Pt) : Prop
    extends Arc φ a b l where
  axis : Axis n (φ a) (φ b)
  mem_iff : ∀ q, q ∈ l ↔ Inside (φ a) (φ b) q

private theorem interval_walk (F : ℕ → Pt) (hi : Function.Injective F)
    (hs : ∀ j, UnitStep (F j) (F (j + 1))) (s t : ℕ) (hle : s ≤ t) :
    ∃ l : List Pt, l.head? = some (F s) ∧ l.getLast? = some (F t) ∧
      l.Nodup ∧ l.IsChain UnitStep ∧
      ∀ q, q ∈ l ↔ ∃ i, s ≤ i ∧ i ≤ t ∧ q = F i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k generalizing s with
  | zero =>
    refine ⟨[F s], rfl, rfl, by simp, by simp, fun q => ?_⟩
    rw [List.mem_singleton]
    constructor
    · exact fun h => ⟨s, le_rfl, le_rfl, h⟩
    · rintro ⟨i, hi, hi', he⟩
      rwa [show i = s by omega] at he
  | succ k ih =>
    obtain ⟨l, hh, hl, hd, hc, hm⟩ := ih (s + 1)
    rw [show s + k.succ = s + 1 + k by omega]
    refine ⟨F s :: l, rfl, ?_, List.nodup_cons.mpr ⟨?_, hd⟩, hc.cons ?_, fun q => ?_⟩
    · rw [List.getLast?_cons, hl]
      rfl
    · intro h
      obtain ⟨i, hl', _, he⟩ := (hm _).mp h
      exact (Nat.ne_of_lt hl') (hi he)
    · intro y hy
      rw [hh, Option.mem_some_iff] at hy
      exact hy.symm ▸ hs s
    · rw [List.mem_cons, hm]
      constructor
      · rintro (he | ⟨i, hu, hv, he⟩)
        · exact ⟨s, le_rfl, by omega, he⟩
        · exact ⟨i, by omega, hv, he⟩
      · rintro ⟨i, hu, hv, he⟩
        rcases hu.eq_or_lt with rfl | hlt
        · exact .inl he
        · exact .inr ⟨i, hlt, hv, he⟩

theorem straight_exists (ha : Axis n (φ a) (φ b))
    (h₁ : (φ a).1 ≤ (φ b).1) (h₂ : (φ a).2 ≤ (φ b).2)
    (hv : ∀ v, Inside (φ a) (φ b) (φ v) → v = a ∨ v = b) :
    ∃ l, Straight n φ a b l := by
  have walk : ∃ l : List Pt, l.head? = some (φ a) ∧ l.getLast? = some (φ b) ∧
      l.Nodup ∧ l.IsChain UnitStep ∧ ∀ q, q ∈ l ↔ Inside (φ a) (φ b) q := by
    rcases ha with ⟨_, _, he⟩ | ⟨_, _, he⟩
    · obtain ⟨l, hh, hl, hd, hc, hm⟩ :=
        interval_walk (fun i => ((φ a).1, i)) (fun _ _ h => congrArg Prod.snd h)
          (by intro j; simp [UnitStep, Nat.dist]) _ _ h₂
      refine ⟨l, hh, hl.trans (congrArg some (Prod.ext he.symm rfl)), hd, hc, fun q => ?_⟩
      rw [hm]
      constructor
      · rintro ⟨i, hu, hw, rfl⟩
        exact ⟨le_rfl, he.ge, hu, hw⟩
      · rintro ⟨hu, hw, hs, ht⟩
        exact ⟨q.2, hs, ht, Prod.ext (by omega) rfl⟩
    · obtain ⟨l, hh, hl, hd, hc, hm⟩ :=
        interval_walk (fun i => (i, (φ a).2)) (fun _ _ h => congrArg Prod.fst h)
          (by intro j; simp [UnitStep, Nat.dist]) _ _ h₁
      refine ⟨l, hh, hl.trans (congrArg some (Prod.ext rfl he.symm)), hd, hc, fun q => ?_⟩
      rw [hm]
      constructor
      · rintro ⟨i, hu, hw, rfl⟩
        exact ⟨hu, hw, le_rfl, he.ge⟩
      · rintro ⟨hu, hw, hs, ht⟩
        exact ⟨q.1, hu, hw, Prod.ext rfl (by omega)⟩
  obtain ⟨l, hh, hl, hd, hc, hm⟩ := walk
  exact ⟨l, ⟨hh, hl, hd, hc, fun v h => hv v ((hm _).mp h)⟩, ha, hm⟩

theorem Straight.onLine (hl : Straight n φ a b l) {q : Pt} (hq : q ∈ l) : OnLine n q := by
  have h := (hl.mem_iff q).mp hq
  unfold Inside at h
  rcases hl.axis with ⟨i, hi, he⟩ | ⟨i, hi, he⟩
  · exact .inl ⟨i.val, by omega⟩
  · exact .inr ⟨i.val, by omega⟩

private theorem collinear {A B C D q : Pt}
    (he : (B.1 = A.1 ∧ D.1 = C.1) ∨ (B.2 = A.2 ∧ D.2 = C.2))
    (h₁ : Inside A B q) (h₂ : Inside C D q)
    (hne : q ≠ A ∧ q ≠ B ∧ q ≠ C ∧ q ≠ D)
    (ha : Inside C D A → A = C ∨ A = D) (hb : Inside C D B → B = C ∨ B = D)
    (hc : Inside A B C → C = A ∨ C = B) (hd : Inside A B D → D = A ∨ D = B) :
    A = C ∧ B = D := by
  simp only [Inside, ne_eq, Prod.ext_iff] at *
  rcases he with he | he <;> omega

theorem Straight.overlap (hi : Function.Injective φ)
    (hc : ∀ i j : Fin (m n + 1), ∃ v, φ v = corner n (i, j))
    (hl : Straight n φ a b l) (hk : Straight n φ c d k)
    {q : Pt} (hql : q ∈ l) (hqk : q ∈ k) (hne : ∀ v, q ≠ φ v) :
    a = c ∧ b = d := by
  have h₁ := (hl.mem_iff q).mp hql
  have h₂ := (hk.mem_iff q).mp hqk
  have same : ((φ b).1 = (φ a).1 ∧ (φ d).1 = (φ c).1) ∨
      ((φ b).2 = (φ a).2 ∧ (φ d).2 = (φ c).2) := by
    unfold Inside at h₁ h₂
    rcases hl.axis with ⟨i, hi', hi''⟩ | ⟨i, hi', hi''⟩ <;>
      rcases hk.axis with ⟨j, hj', hj''⟩ | ⟨j, hj', hj''⟩
    · exact .inl ⟨hi'', hj''⟩
    · obtain ⟨v, hv⟩ := hc i j
      exfalso
      apply hne v
      rw [hv]
      simp only [corner, Prod.ext_iff]
      omega
    · obtain ⟨v, hv⟩ := hc j i
      exfalso
      apply hne v
      rw [hv]
      simp only [corner, Prod.ext_iff]
      omega
    · exact .inr ⟨hi'', hj''⟩
  have guardL : ∀ v, Inside (φ a) (φ b) (φ v) → φ v = φ a ∨ φ v = φ b :=
    fun v h => (hl.avoid v ((hl.mem_iff _).mpr h)).imp (congrArg φ) (congrArg φ)
  have guardR : ∀ v, Inside (φ c) (φ d) (φ v) → φ v = φ c ∨ φ v = φ d :=
    fun v h => (hk.avoid v ((hk.mem_iff _).mpr h)).imp (congrArg φ) (congrArg φ)
  have hu := collinear same h₁ h₂ ⟨hne a, hne b, hne c, hne d⟩
    (guardR a) (guardR b) (guardL c) (guardL d)
  exact ⟨hi hu.1, hi hu.2⟩

end R0067.Compressed.SideArc
