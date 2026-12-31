import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Dist

/-!
# R0067 v2. Game and statements

Coordinates run from 0 to n-1. All histories are at a time between moves.
The strategy sees the past and the currently visible apple. The current
apple is not an argument of the initial state, nor of the state after a meal.
-/

namespace R0067

noncomputable section

abbrev Cell (n : ℕ) := Fin n × Fin n

inductive Rule where
  | forbid
  | allow
  deriving DecidableEq

structure Hist (n : ℕ) where
  start : Cell n
  body : List (Cell n)
  /-- Most recent first. Each pair is (apple observed, destination chosen). -/
  moves : List (Cell n × Cell n)

variable {n : ℕ}

def initial (s : Cell n) : Hist n := ⟨s, [s], []⟩

def free (h : Hist n) : Finset (Cell n) := Finset.univ \ h.body.toFinset

def Adj (u v : Cell n) : Prop :=
  Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1

def Legal (r : Rule) (h : Hist n) (x y : Cell n) : Prop :=
  (∃ u, h.body.head? = some u ∧ Adj u y) ∧
    (y ∉ h.body ∨ (r = .allow ∧ y ≠ x ∧ 3 ≤ h.body.length ∧ h.body.getLast? = some y))

def move (h : Hist n) (x y : Cell n) : Hist n :=
  ⟨h.start, y :: (if y = x then h.body else h.body.dropLast), (x, y) :: h.moves⟩

abbrev Strategy (n : ℕ) := Hist n → Cell n → Cell n

/-- Follow σ with x held fixed. Only the prefix through the first meal is used. -/
def walk (σ : Strategy n) (h : Hist n) (x : Cell n) : ℕ → Hist n
  | 0 => h
  | t + 1 => let g := walk σ h x t; move g x (σ g x)

/-- Number of moves before the eating move. The value on an empty hit set
cannot validate a win because Wins requires an actual hit at this index. -/
def hit (σ : Strategy n) (h : Hist n) (x : Cell n) : ℕ :=
  sInf {t : ℕ | σ (walk σ h x t) x = x}

def next (σ : Strategy n) (h : Hist n) (x : Cell n) : Hist n :=
  walk σ h x (hit σ h x + 1)

/-- All pre-placement prefixes, including the initial state and full leaves.
No branch is discarded based on legality or strategy success. -/
inductive Reach (σ : Strategy n) (s : Cell n) : Hist n → Prop
  | init : Reach σ s (initial s)
  | step {h : Hist n} : Reach σ s h → ∀ x ∈ free h, Reach σ s (next σ h x)

def Wins (r : Rule) (σ : Strategy n) : Prop :=
  ∀ s h, Reach σ s h → ∀ x ∈ free h,
    σ (walk σ h x (hit σ h x)) x = x ∧
    ∀ t ≤ hit σ h x, Legal r (walk σ h x t) x (σ (walk σ h x t) x)

/-- Uniform conditional expectation from the entire observed history h for d
further placements. Used for winning strategies up to the remaining capacity. -/
def avg (σ : Strategy n) : ℕ → Hist n → (Hist n → ℝ) → ℝ
  | 0, h, f => f h
  | d + 1, h, f => (∑ x ∈ free h, avg σ d (next σ h x) f) / (free h).card

def N (n : ℕ) := n ^ 2
def a (n : ℕ) := N n / 100
def k (n : ℕ) := ⌈(2 : ℝ) ^ 24 * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊

def fastProb (σ : Strategy n) (h : Hist n) : ℝ :=
  avg σ (2 * k n) h (fun g => if g.moves.length - h.moves.length ≤ a n then 1 else 0)

def expected (σ : Strategy n) (s : Cell n) : ℝ :=
  avg σ (N n - 1) (initial s) (fun g => g.moves.length)

def uniform (σ : Strategy n) : ℝ :=
  (∑ s : Cell n, expected σ s) / N n

def values (r : Rule) (n : ℕ) : Set ℝ :=
  {v | ∃ σ : Strategy n, Wins r σ ∧ uniform σ = v}

def fastBound (n : ℕ) : ℝ :=
  1 / (32 : ℝ) ^ k n + 4 * (2 : ℝ) ^ (-(k n : ℝ) / 8)

def lower (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-44 : ℤ) * (n : ℝ) ^ (10 / 3 : ℝ)

def lowerArea (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-44 : ℤ) * (N n : ℝ) ^ (5 / 3 : ℝ)

def IntervalClaim : Prop :=
  ∀ (n : ℕ), Even n → 2 ^ 40 ≤ n →
    ∀ (r : Rule) (σ : Strategy n), Wins r σ →
    ∀ s h, Reach σ s h → a n ≤ h.body.length → h.body.length ≤ 2 * a n - 2 * k n →
    fastProb σ h ≤ fastBound n ∧ fastBound n < 1 / 2

def StartClaim : Prop :=
  ∀ (n : ℕ), Even n → 2 ^ 40 ≤ n →
    ∀ (r : Rule) (σ : Strategy n), Wins r σ →
    ∀ s, lower n ≤ expected σ s ∧ lower n = lowerArea n

def OptClaim : Prop :=
  ∀ (n : ℕ), Even n → 2 ^ 40 ≤ n →
    ∃ u v : ℝ, IsLeast (values .allow n) u ∧ IsLeast (values .forbid n) v ∧
      lowerArea n ≤ u ∧ u ≤ v

end
end R0067
