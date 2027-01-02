module

public import ComplexGeometry.Topology.Covering.Quotient.FlatPrincipal
import ComplexGeometry.Topology.Period.Character.CoverPeriod
public import ComplexGeometry.Topology.Period.Character.PeriodEvaluation

/-!
# A covering associated to a locally constant additive cocycle
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

/-- The coefficient group with the discrete topology. -/
def DiscreteShift (R : Type*) := Multiplicative R

namespace DiscreteShift

variable {R : Type*} [AddCommGroup R]

instance : CommGroup (DiscreteShift R) := inferInstanceAs (CommGroup (Multiplicative R))
instance : TopologicalSpace (DiscreteShift R) := ⊥
instance : DiscreteTopology (DiscreteShift R) := ⟨rfl⟩

def ofAdd (r : R) : DiscreteShift R := Multiplicative.ofAdd r
def value (g : DiscreteShift R) : R := Multiplicative.toAdd g

theorem value_mul (g h : DiscreteShift R) : (g * h).value = g.value + h.value := rfl
omit [AddCommGroup R] in
theorem value_ofAdd (r : R) : (ofAdd r).value = r := rfl
theorem ofAdd_zero : ofAdd (0 : R) = 1 := rfl
theorem ofAdd_add (a b : R) : ofAdd (a + b) = ofAdd a * ofAdd b := rfl

abbrev ofReal (r : ℝ) : DiscreteShift ℝ := ofAdd r

theorem value_ofReal (r : ℝ) : (ofReal r).value = r := rfl
theorem ofReal_zero : ofReal 0 = 1 := rfl
theorem ofReal_add (a b : ℝ) : ofReal (a + b) = ofReal a * ofReal b := rfl

end DiscreteShift

/-- Constants on overlaps of an open covering. The chosen
neighborhood of each point is indexed by the point itself. -/
structure PeriodCocycle (X : Type*) [TopologicalSpace X] (R : Type*) [AddCommGroup R] where
  domain : X → Set X
  isOpen : ∀ i, IsOpen (domain i)
  mem : ∀ i, i ∈ domain i
  delta : X → X → X → R
  locally_constant : ∀ i j x, x ∈ domain i → x ∈ domain j →
    ∀ᶠ y in 𝓝 x, delta i j y = delta i j x
  add : ∀ i j k x, x ∈ domain i → x ∈ domain j → x ∈ domain k →
    delta i j x + delta j k x = delta i k x

namespace PeriodCocycle

variable {X : Type*} [TopologicalSpace X] {R : Type*} [AddCommGroup R] (D : PeriodCocycle X R)

theorem delta_self {i x : X} (hi : x ∈ D.domain i) : D.delta i i x = 0 :=
  add_right_cancel ((D.add i i i x hi hi hi).trans (zero_add _).symm)

def core : FiberBundleCore X X (DiscreteShift R) where
  baseSet := D.domain
  isOpen_baseSet := D.isOpen
  indexAt := id
  mem_baseSet_at := D.mem
  coordChange i j x g := g * DiscreteShift.ofAdd (D.delta i j x)
  coordChange_self _ _ hi _ := by rw [D.delta_self hi, DiscreteShift.ofAdd_zero, mul_one]
  continuousOn_coordChange := by
    intro i j z hz
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.congr
      (continuousAt_const (y := z.2 * DiscreteShift.ofAdd (D.delta i j z.1)))
    filter_upwards [continuousAt_fst.eventually (D.locally_constant i j z.1 hz.1.1 hz.1.2),
      continuousAt_snd.eventually (show ∀ᶠ g in 𝓝 z.2, g = z.2 by simp [nhds_discrete])] with y hy hy'
    exact (congrArg₂ (· * ·) hy' (congrArg DiscreteShift.ofAdd hy)).symm
  coordChange_comp := by
    intro i j k x hx g
    rw [mul_assoc, ← DiscreteShift.ofAdd_add, D.add _ _ _ _ hx.1.1 hx.1.2 hx.2]

theorem flat : FlatPrincipal D.core := ⟨fun _ _ _ _ _ g h ↦ mul_assoc g h _⟩

abbrev Total := D.flat.Total
abbrev proj : D.Total → X := D.flat.proj

theorem quotient : IsQuotientCoveringMap D.proj (DiscreteShift R) := D.flat.quotient

/-- An arbitrary function on the base fixes the value of the potential
in the preferred sheet over each point. Only endpoint differences on
closed paths will be used. -/
def potential (b : X → R) (z : D.Total) : R :=
  (D.flat.coord (D.proj z) z).value + b (D.proj z)

theorem potential_smul (b : X → R) (g : DiscreteShift R) (z : D.Total) :
    D.potential b (g • z) = g.value + D.potential b z := by
  have he : D.proj (g • z) = D.proj z := D.quotient.map_smul g
  rw [potential, he, D.flat.coord_smul z g (i := D.proj z) (D.mem _),
    DiscreteShift.value_mul, add_assoc]
  rfl

theorem potential_eq {i : X} (b : X → R) (z : D.Total) (hi : D.proj z ∈ D.domain i) :
    D.potential b z = (D.flat.coord i z).value + D.delta i (D.proj z) (D.proj z) + b (D.proj z) := by
  have hc : D.flat.coord (D.proj z) z = D.flat.coord i z *
      DiscreteShift.ofAdd (D.delta i (D.proj z) (D.proj z)) :=
    D.flat.coord_change z (i := i) (j := D.proj z) hi (D.mem _)
  rw [potential, hc, DiscreteShift.value_mul, DiscreteShift.value_ofAdd]

theorem exists_period [PathConnectedSpace X] (b : X → R) :
    ∃! L : FirstHomology X →+ R, IsCoverPeriod D.quotient.isCoveringMap (D.potential b) L :=
  existsUnique_cover_period D.quotient (fun g ↦ ⟨_, D.potential_smul b g⟩)

end PeriodCocycle

end ComplexGeometry
