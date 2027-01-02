module

public import ComplexGeometry.Curve.Trace.DifferentialTrace
public import ComplexGeometry.Fibration.Residue.Trace.ResidueAdjunction
public import ComplexGeometry.Curve.Trace.DifferentialTraceGerm

/-!
# The bilinear pairing with numerators on a horizontal divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable {ι : Type*} {L : LineCocycle E M ι} (s : L.sections)
variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hz : ∀ y, s.val (j y) = 0)
  (hdj : ∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  (hds : ∀ y, Surjective (sectionDifferential s (j y)))

variable [T2Space D] (hcl : IsClosedMap (p ∘ j)) (hf : ∀ t, ((p ∘ j) ⁻¹' {t}).Finite)

/-- Push the horizontal residue form to the curve, including the
branch values of the finite map. -/
def residueTrace : (canonicalLine E M).sections →ₗ[ℂ] (L.pullback hj).sections →ₗ[ℂ]
    (canonicalLine ℂ B).sections where
  toFun η :=
    { toFun := fun v ↦ differentialTrace (hp.comp hj) hcl hf (residueForm e s hj hz hdj hds η v)
      map_add' := by
        intro v w
        rw [← map_add]
        apply congrArg
        apply Subtype.ext
        funext y
        simp only [residueForm_apply, Submodule.coe_add, Pi.add_apply]
        ring
      map_smul' := by
        intro c v
        rw [RingHom.id_apply, ← map_smul]
        apply congrArg
        apply Subtype.ext
        funext y
        simp only [residueForm_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
        ring }
  map_add' := by
    intro η ξ
    apply LinearMap.ext
    intro v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [← map_add]
    apply congrArg
    apply Subtype.ext
    funext y
    simp only [residueForm_apply, Submodule.coe_add, Pi.add_apply]
    ring
  map_smul' := by
    intro c η
    apply LinearMap.ext
    intro v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [← map_smul]
    apply congrArg
    apply Subtype.ext
    funext y
    simp only [residueForm_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    ring

theorem residueTrace_apply (η : (canonicalLine E M).sections) (v : (L.pullback hj).sections) :
    residueTrace e hp s hj hz hdj hds hcl hf η v =
      differentialTrace (hp.comp hj) hcl hf (residueForm e s hj hz hdj hds η v) :=
  rfl

theorem residueTrace_smul_left (a : HolomorphicFunction ℂ B)
    (η : (canonicalLine E M).sections) (v : (L.pullback hj).sections) :
    residueTrace e hp s hj hz hdj hds hcl hf (holomorphicPullback hp a • η) v =
      a • residueTrace e hp s hj hz hdj hds hcl hf η v := by
  rw [residueTrace_apply, residueTrace_apply, ← differentialTrace_smul]
  apply congrArg
  apply Subtype.ext
  funext y
  simp only [residueForm_apply, sections_smul_apply, holomorphicPullback_apply, comp_apply]
  ring

theorem residueTrace_smul_right (a : HolomorphicFunction ℂ B)
    (η : (canonicalLine E M).sections) (v : (L.pullback hj).sections) :
    residueTrace e hp s hj hz hdj hds hcl hf η (holomorphicPullback (hp.comp hj) a • v) =
      a • residueTrace e hp s hj hz hdj hds hcl hf η v := by
  rw [residueTrace_apply, residueTrace_apply, ← differentialTrace_smul]
  apply congrArg
  apply Subtype.ext
  funext y
  simp only [residueForm_apply, sections_smul_apply, holomorphicPullback_apply]
  ring

end LineCocycle

end ComplexGeometry
