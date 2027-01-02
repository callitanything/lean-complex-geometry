module

import ComplexGeometry.Fibration.Sphere.Period.IntegralSection
import ComplexGeometry.Sheaf.Constant.Restriction.IntegralRelation
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Sheaf.Constant.Holomorphic.ConstantHolomorphicClass

/-! # Nonvanishing of real periods on fibers over the sphere -/

public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hp hsurj hc in
/-- A nonzero integral holomorphic period has nonzero real restriction to every fiber. -/
theorem integralPeriod_realRestriction_ne_zero_sphere
    (v : Hs (GX (TopCat.of X) ℤ) 1) (hv : integralHolomorphicClass E X 1 v ≠ 0)
    (b : RiemannSphere) :
    BaseMap.pullConstant (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) ℝ 1
      (Sheaf.H.map (coefficient (TopCat.of X) (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap) 1 v) ≠ 0 := by
  let q : C(X, RiemannSphere) := ⟨p, hp.continuous⟩
  have hl : LocallyFromCoefficients q (Int.castRingHom ℂ).toAddMonoidHom
      (integralHolomorphicClass E X 1 v) := by
    intro b
    refine ⟨⊤, trivial, ?_, ?_⟩
    · exact BaseMap.pullConstant (Trace.incl (X := TopCat.of X) ((Opens.comap q ⊤ : Opens X) : Set X)) ℤ 1 v
    · exact pullback_constantHolomorphicClass E (Opens.comap q ⊤) (Int.castRingHom ℂ).toAddMonoidHom v
  obtain ⟨γ, hγ, _⟩ := hl.existsUnique_integralSection_sphere hp hsurj hc hv
  have hn := (hγ b).2.1
  let w := Sheaf.H.map (coefficient (TopCat.of X)
    (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap) 1 v
  have he : constantHolomorphicClass E X Complex.ofRealHom.toAddMonoidHom 1 w =
      integralHolomorphicClass E X 1 v := by
    change Sheaf.H.map (constantToHolomorphic E X Complex.ofRealHom.toAddMonoidHom) 1
      (Sheaf.H.map (coefficient (TopCat.of X) (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap) 1 v) = _
    rw [← Sheaf.H.map_comp_apply, constantToHolomorphic_comp]
    congr 1
  intro hz
  have hz' : BaseMap.pullConstant (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) ℝ 1 w = 0 := hz
  have hmap := congrArg
    (Sheaf.H.map (constantToRestrictions E (p ⁻¹' {b}) Complex.ofRealHom.toAddMonoidHom) 1) hz'
  simp only [map_zero] at hmap
  have hr := holomorphicRestriction_constant (E := E) (Z := p ⁻¹' {b})
    Complex.ofRealHom.toAddMonoidHom 1 w
  apply hn
  rw [← he]
  exact hr.trans hmap

end ComplexGeometry
