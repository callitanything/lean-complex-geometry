module

public import ComplexGeometry.LineBundle.Section.Trivial
import ComplexGeometry.Manifold.VectorField.VelocityDifferential
public import ComplexGeometry.Manifold.VectorField.ChartVelocity

/-!
# A nowhere vanishing field from a trivial line and compatible local velocities
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (L : LineCocycle E X ι) (V : ι → X → E)

/-- Contract inverse transition factors with a frame of the twisting line. -/
theorem exists_field_of_trivial (ht : L.IsTrivial)
    (hV : ∀ i x, x ∈ L.domain i → IsHolomorphicVectorFieldAt (V i) x)
    (hg : ∀ i j x, x ∈ L.domain i → x ∈ L.domain j →
      V j x = (L.factor i j x)⁻¹ • V i x)
    (hn : ∀ i x, x ∈ L.domain i → V i x ≠ 0) :
    ∃ W : X → E, (∀ x, IsHolomorphicVectorFieldAt W x) ∧ ∀ x, W x ≠ 0 := by
  obtain ⟨s,hs⟩ := ht
  let W := fun x ↦ s.val x • V (L.indexAt x) x
  have hw (i : ι) (x : X) (hx : x ∈ L.domain i) :
      W x = L.coeff s.val i x • V i x := by
    rw [hg _ _ x (L.mem_domain x) hx,smul_smul,coeff,mul_comm _ (s.val x),mul_assoc,
      mul_inv_cancel₀ (L.factor_ne_zero (L.mem_domain x) hx),mul_one]
  refine ⟨W,fun x ↦ ?_,fun x ↦ smul_ne_zero (hs x) (hn _ x (L.mem_domain x))⟩
  let i := L.indexAt x
  have hi := L.mem_domain x
  have ho := (L.domain i).isOpen.mem_nhds hi
  have h := (hV i x hi).smul ((s.property i x hi).contMDiffAt ho)
  unfold IsHolomorphicVectorFieldAt at h ⊢
  apply h.congr_of_eventuallyEq
  filter_upwards [ho] with y hy
  exact congrArg (tangentCoordChange 𝓘(ℂ,E) y x y) (hw i y hy)

end ComplexGeometry.LineCocycle
