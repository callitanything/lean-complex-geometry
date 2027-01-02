module

import ComplexGeometry.Surface.Blowup.Transform.StrictCoefficient
import ComplexGeometry.Divisor.DefiningSection.DefiningPlaneEquation
public import ComplexGeometry.Divisor.Equation.PlaneEquation
public import ComplexGeometry.Surface.Blowup.Transform.StrictTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# An exact transformed equation up to the chosen local frames
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open RiemannSphere
open scoped RiemannSphere

open LineCocycle

namespace PointBlowup

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  {ι : Type*} {L : LineCocycle E X ι} (s : L.sections)
  (hs : L.multiplicityAt s a ≠ ⊤)

variable {φ : ℂ × ℂ → X} {F : ℂ × ℂ → ℂ} {c : Bool} {b : ℂ}
  {ψ : ℂ × ℂ → PointBlowup e a} {m k : ℕ}

/-- Absorb the two frame changes into the new equation. The exceptional
factor in this identity is precisely the first coordinate to the
power given by the intrinsic multiplicity. -/
theorem exists_planeEquation_strictTransform
    (hφ : IsPlaneEquation s φ F 0) (h0 : φ 0 = a)
    (hψ : IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ ψ (0,b))
    (he : blowdown e a ∘ ψ =ᶠ[𝓝 (0,b)] φ ∘ model c) :
    ∃ G : ℂ × ℂ → ℂ, IsPlaneEquation (strictTransform e a s hs) ψ G (0,b) ∧
      ∀ᶠ q in 𝓝 ((0,b) : ℂ × ℂ), F (model c q) = q.1^(L.multiplicityAt s a).toNat * G q := by
  have hE := (isDefiningSection_exceptional e a).isPlaneEquation_fst hψ
    (exceptional_iff_of_adapted_chart e a hφ.chart h0 he)
  have hm : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (model c) (0,b) :=
    contMDiffAt_iff_contDiffAt.mpr (contDiff_model c).contDiffAt
  obtain ⟨U,hU,hUn,hUe⟩ := hφ.equation.comp hm ((model_eq_zero c _).mpr rfl)
  obtain ⟨V,hV,hVn,hVe⟩ := hE.equation.symm
  let p := ψ (0,b)
  let n := (L.multiplicityAt s a).toNat
  let B := strictTransformLine e a s
  let g := B.coeff (strictTransform e a s hs).val (B.indexAt p) ∘ ψ
  let W := fun q ↦ U q * V q ^ n
  have hn : W (0,b) ≠ 0 := mul_ne_zero hUn (pow_ne_zero _ hVn)
  have hw : ContMDiffAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ) ∞ W (0,b) := hU.mul (hV.pow n)
  refine ⟨fun q ↦ W q * g q,⟨hψ,W,hw,hn,Eventually.of_forall fun _ ↦ rfl⟩,?_⟩
  have hp : blowdown e a p = φ 0 :=
    he.eq_of_nhds.trans (congrArg φ ((model_eq_zero c _).mpr rfl))
  filter_upwards [he,hUe,hVe,hψ.contMDiffAt.continuousAt.eventually
    (strictTransform_coeff_mul e a s hs p)] with q hq hu hv hg
  change blowdown e a (ψ q) = φ (model c q) at hq
  change F (model c q) = U q * L.coeff s.val (L.indexAt (φ 0)) (φ (model c q)) at hu
  change (exceptionalLine e a).coeff (exceptionalSection e a).val
    ((exceptionalLine e a).indexAt p) (ψ q) = V q * q.1 at hv
  rw [hp,hq,hv,mul_pow] at hg
  rw [hu,← hg]
  change U q * (g q * (V q ^ n * q.1 ^ n)) = q.1 ^ n * (U q * V q ^ n * g q)
  ring

end PointBlowup

end ComplexGeometry
