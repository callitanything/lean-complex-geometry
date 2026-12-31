module
public import ComplexGeometry.Curve.Map.CurveRamification
public import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity

/-! # Local multiplicities under composition of maps of curves -/

public noncomputable section
open Function Filter Set IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open TauCeti.RiemannSurface
variable {A B C : Type*} [TopologicalSpace A] [ChartedSpace ℂ A] [IsManifold 𝓘(ℂ) ∞ A]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]

omit [IsManifold 𝓘(ℂ) ∞ A] [IsManifold 𝓘(ℂ) ∞ B] in
/-- The natural-valued local multiplicity is the extended ramification index converted to ℕ. -/
theorem localMultiplicity_eq_ramificationIndexAt (f : A → B) (x : A) :
    localMultiplicity f x = (ramificationIndexAt f x).toNat := by
  simp [localMultiplicity_def, analyticOrderNatAt, ramificationIndexAt, curveOrderAt,
    curveParameter, Function.comp_def]

/-- Local multiplicities multiply under composition of holomorphic curve maps. -/
theorem localMultiplicity_comp (f : A → B) (g : B → C) (x : A)
    (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g (f x)) :
    localMultiplicity (g ∘ f) x = localMultiplicity g (f x) * localMultiplicity f x := by
  have hgpar : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (curveParameter (g (f x)) ∘ g) (f x) :=
    (contMDiffAt_curveParameter (g (f x))).comp (f x) hg
  have hcomp := curveOrderAt_comp (p := f) (b := x) hgpar hf
  change ramificationIndexAt (g ∘ f) x = ramificationIndexAt g (f x) *
    ramificationIndexAt f x at hcomp
  rw [localMultiplicity_eq_ramificationIndexAt, localMultiplicity_eq_ramificationIndexAt,
    localMultiplicity_eq_ramificationIndexAt, hcomp, ENat.toNat_mul]

/-- Postcomposition with a biholomorphism preserves local multiplicity. -/
theorem localMultiplicity_post_diffeomorph (f : A → B)
    (e : B ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ C) (x : A) (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f x) :
    localMultiplicity (e ∘ f) x = localMultiplicity f x := by
  have he : ramificationIndexAt (e : B → C) (f x) = 1 :=
    ramificationIndexAt_eq_one_of_leftInverse (e.contMDiff _) (e.symm.contMDiff _)
      (Eventually.of_forall e.symm_apply_apply)
  rw [localMultiplicity_comp f e x hf (e.contMDiff _),
    localMultiplicity_eq_ramificationIndexAt, he, ENat.toNat_one, one_mul]
end ComplexGeometry
