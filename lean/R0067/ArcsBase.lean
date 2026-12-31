import R0067.PlaneBase
import R0067.Graph
import R0067.Crossings

/-!
# Realizing the compressed graph from (3) in the doubled grid

A square with index i has center coordinate 2i+1. Its lower boundary is 2i.
A coarse boundary is an even coordinate, and each head step has an integral
midpoint. The compressed graph only counts corners, crossings and endpoints.
-/

namespace R0067.Compressed

open Plane

noncomputable section

variable {n : ℕ} [Scale n]

abbrev Points (hn : 2 ^ 40 ≤ n) (u : Cell n) (p : List (Cell n)) :=
  V (m n) (crossings (block hn) u p)

def coarse (hn : 2 ^ 40 ≤ n) (z : Cell n) :=
  (Partition.snake (m n)).symm (block hn z)

def corner (n : ℕ) [Scale n] (x : Cell (m n + 1)) : Pt :=
  (2 * Partition.cut n x.1.val, 2 * Partition.cut n x.2.val)

def center (u : Cell n) : Pt := (2 * u.1.val + 1, 2 * u.2.val + 1)

def mid (e : Edge n) : Pt :=
  (e.1.1.val + e.2.1.val + 1, e.1.2.val + e.2.2.val + 1)

def pos (hn : 2 ^ 40 ≤ n) (u : Cell n) (p : List (Cell n)) : Points hn u p → Pt
  | .inl x => corner n x
  | .inr (.inl e) => mid e.val
  | .inr (.inr false) => center u
  | .inr (.inr true) => center ((u :: p).getLast (by simp))

def OnLine (n : ℕ) [Scale n] (q : Pt) : Prop :=
  (∃ i, q.1 = 2 * Partition.cut n i) ∨ ∃ i, q.2 = 2 * Partition.cut n i

structure Arc {α : Type} (φ : α → Pt) (a b : α) (l : List Pt) : Prop where
  head : l.head? = some (φ a)
  last : l.getLast? = some (φ b)
  nodup : l.Nodup
  chain : l.IsChain UnitStep
  avoid : ∀ v, φ v ∈ l → v = a ∨ v = b

structure Drawing {α : Type} (φ : α → Pt) (D : α → α → Prop) (P : Pt → Prop) : Prop where
  exists_arcs : ∃ R : α → α → List Pt → Prop,
    (∀ a b, D a b → ∃ l, R a b l) ∧
    (∀ a b l, R a b l → Arc φ a b l) ∧
    (∀ a b l q, R a b l → q ∈ l → (∀ v, q ≠ φ v) → P q) ∧
    (∀ a b l c d k q, R a b l → R c d k → q ∈ l → q ∈ k →
      (∀ v, q ≠ φ v) → a = c ∧ b = d)

def sidePair (hn : 2 ^ 40 ≤ n) (u : Cell n) (p : List (Cell n)) (a b : Points hn u p) :=
  ∃ x y, Side x y ∧ [a,b] <:+: side (coarse hn) (crossings (block hn) u p) x y

def tracePair (hn : 2 ^ 40 ≤ n) (u : Cell n) (p : List (Cell n)) (a b : Points hn u p) :=
  [a,b] <:+: trace (m n) (crossings (block hn) u p)

end
end R0067.Compressed
