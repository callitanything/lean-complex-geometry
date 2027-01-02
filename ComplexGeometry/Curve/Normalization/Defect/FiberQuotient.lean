module

public import ComplexGeometry.Fibration.DirectImage.Frame.DirectStalkCoefficients
import ComplexGeometry.Manifold.Immersion.SurjectiveGerms
import ComplexGeometry.Sheaf.Stalk.StalkExact

/-!
# The vector space of branch germs modulo ambient functions
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {b : B} {x : M}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)

open holomorphicGerms

/-- Tuples of germs modulo those obtained from one germ on the target. -/
abbrev holomorphicGerms.fiberQuotient (x : M) :=
  (∀ a : ↥(i ⁻¹' {x}), ↥(holomorphicGerms F a.val)) ⧸
    LinearMap.range (fiberPullback hi x).toLinearMap

theorem holomorphicGerms.subsingleton_fiberQuotient_iff :
    Subsingleton (fiberQuotient hi x) ↔ Surjective (fiberPullback hi x) := by
  constructor
  · intro h v
    exact (Submodule.Quotient.mk_eq_zero _).mp
      (Subsingleton.elim (Submodule.Quotient.mk v : fiberQuotient hi x) 0)
  · intro h
    apply _root_.subsingleton_of_forall_eq 0
    intro u
    obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ u
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h v)

namespace LineCocycle

variable {κ : Type*} (K : LineCocycle E M κ)

/-- Obstruction to extending sections from the source across a fiber. -/
abbrev pullbackQuotient := cokernel (K.pullbackUnit hi)

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ,F) ∞ B]
variable [T2Space B] (hc : IsClosedMap i) (hf : (i ⁻¹' {x}).Finite)

/-- In the frames pulled back from one frame, the stalk of the cokernel
is the same vector space for every line bundle. -/
def pullbackQuotientStalkEquiv :
    moduleStalk (K.pullbackQuotient hi) x ≃ₗ[ℂ] fiberQuotient hi x := by
  let e := K.directStalkCoeffEquiv hi hc hf
  let g := moduleStalkMap x (cokernel.π (K.pullbackUnit hi))
  let q := g.comp e.symm.toLinearMap
  have hs : Surjective q := (surjective_moduleStalkMap x _).comp e.symm.surjective
  have hk : LinearMap.ker q = LinearMap.range (fiberPullback hi x).toLinearMap := by
    ext v
    change g (e.symm v) = 0 ↔ ∃ u, fiberPullback hi x u = v
    rw [show g (e.symm v) = 0 ↔ _ from exact_cokernel_moduleStalkMap x (K.pullbackUnit hi) _]
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨K.stalkEquiv x w,(K.directStalkCoeffEquiv_pullbackUnit hi hc hf w).symm.trans
        ((congrArg e hw).trans (e.apply_symm_apply v))⟩
    · rintro ⟨u,rfl⟩
      refine ⟨(K.stalkEquiv x).symm u,e.injective ?_⟩
      exact (K.directStalkCoeffEquiv_pullbackUnit hi hc hf _).trans
        ((congrArg (fiberPullback hi x) ((K.stalkEquiv x).apply_symm_apply u)).trans
          (e.apply_symm_apply _).symm)
  exact (q.quotKerEquivOfSurjective hs).symm.trans (Submodule.quotEquivOfEq _ _ hk)

include hc hf in
theorem subsingleton_pullbackQuotient_stalk_iff :
    Subsingleton (moduleStalk (K.pullbackQuotient hi) x) ↔ Subsingleton ↥(i ⁻¹' {x}) ∧
      ∀ b, i b = x → Injective (mfderiv 𝓘(ℂ,F) 𝓘(ℂ,E) i b) := by
  rw [← surjective_fiberPullback_iff hi, ← subsingleton_fiberQuotient_iff]
  exact (K.pullbackQuotientStalkEquiv hi hc hf).toEquiv.subsingleton_congr

end LineCocycle

end ComplexGeometry
