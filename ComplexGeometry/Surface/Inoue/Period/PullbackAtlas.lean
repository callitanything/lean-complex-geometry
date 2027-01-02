module

public import ComplexGeometry.Fibration.RegularFiber.Basic
public import ComplexGeometry.Surface.Inoue.Family.Models
import ComplexGeometry.Surface.Inoue.Family.ModelFiber
import ComplexGeometry.Surface.Inoue.Upper.Family.PatchFiber

/-!
# The intrinsic complex surface of every fiber after holomorphic base change
-/

public section

open Function Set
open scoped Manifold ContDiff ComplexGeometry.InouePlus

namespace ComplexGeometry.InouePlus

variable (P : InouePlus) {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [LocallyCompactSpace B]
  {g : B → ℂ} (hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g)

theorem hasInoueModel_pullback :
    HasInoueModel ((ℂ × ℂ) × ℂ) (P.toBase hg) :=
  .pullback P hg (Diffeomorph.refl _ _ _) (fun _ ↦ rfl)

theorem toBase_surjective_mfderiv (x : P.Pullback hg) :
    Surjective (mfderiv 𝓘(ℂ, (ℂ × ℂ) × ℂ) 𝓘(ℂ) (P.toBase hg) x) :=
  (P.pullbackCover hg).fullPatch.surjective_mfderiv (P.toBase_holomorphic hg) x trivial

/-- Even at a critical point of the change of parameter, the projection
of the pullback is a submersion and the intrinsic fiber is an Inoue surface. -/
theorem isInoueSurface_pullbackFiber (b : B) :
    letI := (regularFiberAtlas (LinearEquiv.refl ℂ ((ℂ × ℂ) × ℂ))
      (P.toBase_holomorphic hg) b (fun x _ ↦ P.toBase_surjective_mfderiv hg x)).chartedSpace
    IsInoueSurface (ℂ × ℂ) ↥(P.toBase hg ⁻¹' {b}) :=
  (P.hasInoueModel_pullback hg).isInoueSurface b
    (regularFiberAtlas (LinearEquiv.refl ℂ ((ℂ × ℂ) × ℂ))
      (P.toBase_holomorphic hg) b (fun x _ ↦ P.toBase_surjective_mfderiv hg x))

end ComplexGeometry.InouePlus
