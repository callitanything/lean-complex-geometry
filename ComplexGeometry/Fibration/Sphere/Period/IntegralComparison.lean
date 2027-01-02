module

import ComplexGeometry.Sheaf.Period.Integral.IntegralSmoothValue
import ComplexGeometry.Fibration.Sphere.Rank.FirstValueExt
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Sheaf.Coefficient.Map.CoefficientFirstToHolomorphic
public import ComplexGeometry.Sheaf.InverseImage.Germ.SubsetRestriction
import ComplexGeometry.Fibration.RegularValue.DiscreteCriticalValues

/-!
# Identification of the global coefficient image by regular fiber values
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

open scoped RiemannSphere

variable {E : Type*} {X : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

include hsurj hc

theorem integralFirstToHolomorphic_eq_edge_sphere
    (γ : integralFirstSections (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) ⊤) (x : holomorphicCohomology E X 1)
    (h : ∀ b, (∀ y, p y = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y)) →
      holomorphicRestriction E (p ⁻¹' {b}) 1 x =
        Sheaf.H.map (constantToRestrictions E (p ⁻¹' {b}) (Int.castRingHom ℂ).toAddMonoidHom) 1
          (integralFirstValue (⟨p, hp.continuous⟩ : C(X, RiemannSphere)) hp.continuous.isProperMap
            b (U := ⊤) trivial γ)) :
    integralFirstToHolomorphic hp γ = holomorphicFirstEdge hp x := by
  classical
  let K : Set RiemannSphere := p '' {y | ¬ Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y)}
  have hK : K.Finite := finite_criticalValues_curve hp hp.continuous.isClosedMap
  obtain ⟨b, hb⟩ := hK.exists_notMem
  obtain ⟨y, hy⟩ := hsurj b
  have hsur : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y) := by
    by_contra hn
    exact hb ⟨y, hn, hy⟩
  let f : E →ₗ[ℂ] ℂ := (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y).toLinearMap
  let F := LinearMap.ker f
  have hf : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsur
  have hdim : Module.finrank ℂ E = Module.finrank ℂ (F × ℂ) := by
    have hr := LinearMap.finrank_range_add_finrank_ker f
    rw [hf, finrank_top, Module.finrank_self] at hr
    rw [Module.finrank_prod, Module.finrank_self]
    exact hr.symm.trans (Nat.add_comm _ _)
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim
  have hd : ∀ y, p y ∉ K → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y) := by
    intro y hy
    by_contra hn
    exact hy ⟨y, hn, rfl⟩
  apply holomorphicFirstValue_ext_sphere hp hK hd e hsurj hc
  intro c hck
  let A := regularFiberAtlas e hp c (fun y hy ↦ hd y (hy.symm ▸ hck))
  let : ChartedSpace F ↥(p ⁻¹' {c}) := A.chartedSpace
  change holomorphicFirstValue hp A.contMDiff_val (b := c) (fun z ↦ z.property)
    (integralFirstToHolomorphic hp γ) =
      holomorphicFirstValue hp A.contMDiff_val (b := c) (fun z ↦ z.property)
        (holomorphicFirstEdge hp x)
  exact holomorphicFirstValue_integralFirstToHolomorphic_eq_edge hp hp.continuous.isProperMap c
    A.contMDiff_val x γ (h c (fun y hy ↦ hd y (hy.symm ▸ hck)))

end ComplexGeometry
