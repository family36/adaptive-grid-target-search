import LeanPool.PlanarSeparator.Kasteleyn.Spec
import Mathlib.Data.Nat.Dist

/-! A subdivision of a finite simple graph in the square lattice. -/

namespace R0067.Plane

abbrev Pt := ℕ × ℕ

def UnitStep (p q : Pt) : Prop :=
  Nat.dist p.1 q.1 + Nat.dist p.2 q.2 = 1

variable {V : Type*}

/-- Each oriented edge is drawn as a simple unit lattice path.
Distinct edge interiors are disjoint and avoid graph vertices. -/
structure Paths (G : SimpleGraph V) where
  pos : V → Pt
  injective : Function.Injective pos
  trace : G.Dart → List Pt
  head : ∀ d, (trace d).head? = some (pos d.fst)
  reverse : ∀ d, trace d.symm = (trace d).reverse
  nodup : ∀ d, (trace d).Nodup
  chain : ∀ d, (trace d).IsChain UnitStep
  avoid : ∀ d v, pos v ∈ trace d → v = d.fst ∨ v = d.snd
  disjoint : ∀ d e p, p ∈ trace d → p ∈ trace e → (∀ v, p ≠ pos v) → d = e ∨ d = e.symm

variable {G : SimpleGraph V}

def Paths.Depart (t : Paths G) (d : G.Dart) (x y : Pt) : Prop :=
  ∃ l r, t.trace d = l ++ x :: y :: r

/-- Local consequences used to follow one side of an edge through bends. -/
structure Regular (t : Paths G) : Prop where
  unique : ∀ d e x y, t.Depart d x y → t.Depart e x y → d = e
  out : ∀ d x y z, t.Depart d x y → t.Depart d x z → y = z
  rev : ∀ d x y, t.Depart d x y → t.Depart d.symm y x
  step : ∀ d x y, t.Depart d x y → UnitStep x y
  source : ∀ d v y, t.Depart d (t.pos v) y → d.fst = v
  exists_out : ∀ d, ∃ y, t.Depart d (t.pos d.fst) y
  inside : ∀ d e x y z, (∀ v, x ≠ t.pos v) → t.Depart d x y → t.Depart e x z →
    d = e ∨ d = e.symm
  inside_pair : ∀ d x y, (∀ v, x ≠ t.pos v) → t.Depart d x y → ∃ z, t.Depart d.symm x z
  linked : ∀ d (P : Pt → Pt → Prop),
    (∀ y, t.Depart d (t.pos d.fst) y → P (t.pos d.fst) y) →
    (∀ x y z, t.Depart d x y → t.Depart d y z → (∀ v, y ≠ t.pos v) → P x y → P y z) →
    ∀ x y, t.Depart d x y → P x y

end R0067.Plane
