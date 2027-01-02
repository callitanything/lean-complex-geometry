module

public import ComplexGeometry.Sheaf.Module.Frame.FrameValue
import ComplexGeometry.LineBundle.Pullback.PullbackOpen
public import ComplexGeometry.LineBundle.Section.Restriction
public import ComplexGeometry.LineBundle.Sheaf.Module
import ComplexGeometry.LineBundle.Frame.LocalFrame

/-!
# The line cocycle of a sheaf with specified local frames

Its transition function from chart i to chart j is the coefficient
of frame i in frame j. Reading the coefficients of any section gives
a section of this line, naturally on every open.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))

/-- Chosen trivializations of a holomorphic module. -/
structure FrameCover (ι : Type*) where
  domain : ι → Opens X
  indexAt : X → ι
  mem_domain : ∀ x, x ∈ domain (indexAt x)
  frame : ∀ i, onOpen N (domain i)
  basis : ∀ i, IsFrame N (frame i)

namespace FrameCover

variable {N} {ι : Type*} (C : FrameCover N ι)
  {U V : Opens X} {i : ι}

def line : LineCocycle E X ι where
  domain := C.domain
  indexAt := C.indexAt
  mem_domain := C.mem_domain
  factor i j := (C.basis j).value (C.frame i)
  regular i j := (C.basis j).contMDiffOn_value (C.frame i)
  self i _ h := (C.basis i).value_self h
  comp i j k _ hi hj hk := (C.basis j).value_change (C.frame i) (C.basis k) hj hk hi

/-- Pointwise coefficient in the preferred frame. -/
def value (v : onOpen N U) (x : X) : ℂ := (C.basis (C.indexAt x)).value v x

theorem coeff_value (v : onOpen N U) {x : X} (hx : x ∈ U) (hi : x ∈ C.domain i) :
    C.line.coeff (C.value v) i x = (C.basis i).value v x :=
  ((C.basis (C.indexAt x)).value_change v (C.basis i) (C.mem_domain x) hi hx).symm

theorem value_mem (v : onOpen N U) :
    C.value v ∘ (Subtype.val : U → X) ∈ C.line.sectionsOn U := by
  apply C.line.mem_sectionsOn_iff_coeff.mpr
  intro i
  apply ((C.basis i).contMDiffOn_value v).congr
  intro x hx
  exact C.coeff_value v hx.1 hx.2

/-- Read coefficients over an arbitrary open. -/
def read (U : Opens X) : onOpen N U →ₗ[HolomorphicFunction E U] C.line.sectionsOn U where
  toFun v := ⟨C.value v ∘ Subtype.val, C.value_mem v⟩
  map_add' u v := by
    apply Subtype.ext
    funext x
    change C.value (u + v) x.val = C.value u x.val + C.value v x.val
    have h : x.val ∈ U ⊓ C.domain (C.indexAt x.val) := ⟨x.property, C.mem_domain x.val⟩
    unfold value
    simp only [IsFrame.value, dite_eq_left h, map_add]
    rfl
  map_smul' g v := by
    apply Subtype.ext
    funext x
    change C.value (g • v) x.val = g x * C.value v x.val
    have h : x.val ∈ U ⊓ C.domain (C.indexAt x.val) := ⟨x.property, C.mem_domain x.val⟩
    unfold value
    simp only [IsFrame.value, dite_eq_left h, map_smulₛₗ]
    rfl

theorem read_restrict (j : V ≤ U) (v : onOpen N U) :
    C.line.restrictSections j (C.read U v) = C.read V (restrict N j v) := by
  apply Subtype.ext
  funext x
  exact ((C.basis (C.indexAt x.val)).value_restrict v j (C.mem_domain x.val) x.property).symm

private theorem localCoeffEquiv_read (iU : U ≤ C.domain i) (v : onOpen N U) :
    C.line.localCoeffEquiv iU (C.read U v) = (C.basis i).coeff iU v := by
  ext x
  refine (C.line.localCoeffEquiv_apply iU (C.read U v) x).trans ?_
  change C.line.coeff (C.value v) i x.val = _
  rw [C.coeff_value v x.property (iU x.property),
    (C.basis i).value_eq v le_rfl iU x.property, restrict_self]

theorem bijective_read (iU : U ≤ C.domain i) : Bijective (C.read U) := by
  apply ((C.line.localCoeffEquiv iU).bijective.of_comp_iff' _).mp
  rw [show (C.line.localCoeffEquiv iU) ∘ (C.read U) = (⇑((C.basis i).coeff iU)) from
    funext (C.localCoeffEquiv_read iU)]
  exact ((C.basis i).coeff iU).bijective

end FrameCover

end ComplexGeometry.HolomorphicModule
