module

import ComplexGeometry.Curve.Sphere.ConstantMap
import ComplexGeometry.AnalyticSet.Hypersurface.DoubleImage
import ComplexGeometry.Fibration.RegularFiber.FiberHypersurface
import ComplexGeometry.Fibration.Connected.GeneralFibers
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Topology.Betti.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Disjoint images of fibers under a two-sheeted projection
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open scoped RiemannSphere

variable {E F : Type*} {M Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace F M] [TopologicalSpace Y] [ChartedSpace E Y]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ Y] {p : Y → M} [PreconnectedSpace Y]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [ConnectedSpace B] [CompactSpace B]

/-- It suffices to parametrize a single fiber. No action of the
involution on the base curve is postulated. -/
theorem exists_disjoint_hypersurfaces_of_pair
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) (hs : Surjective p)
    {σ : Y → Y} (hσ : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ σ)
    (hpair : ∀ x y, p x = p y ↔ x = y ∨ σ x = y)
    (hb : 0 < firstBettiNumber B) {f : Y → B} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f) (hu : Surjective f)
    {b : B} {i : RiemannSphere → Y} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
    (he : range i = f ⁻¹' {b}) :
    ∃ S T : Set M, IsAnalyticHypersurface F S ∧ IsAnalyticHypersurface F T ∧
      S.Nonempty ∧ T.Nonempty ∧ Disjoint S T := by
  let : Infinite B := infinite_curve B
  have hA (a : B) : IsAnalyticHypersurface F (p '' (f ⁻¹' {a})) := by
    obtain ⟨a',ha⟩ := exists_ne a
    obtain ⟨x,rfl⟩ := hu a'
    exact (isAnalyticHypersurface_fiber hf ⟨x,ha⟩).image_of_pair hp hs hσ hpair
  have hN (a : B) : (p '' (f ⁻¹' {a})).Nonempty := by
    obtain ⟨y,hy⟩ := hu a
    exact ⟨_,y,hy,rfl⟩
  obtain ⟨z⟩ := (inferInstance : Nonempty RiemannSphere)
  let g := f ∘ σ ∘ i
  have hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g := hf.comp (hσ.contMDiff.comp hi)
  obtain ⟨c,hc⟩ := ((finite_singleton (g z)).insert b).exists_notMem
  refine ⟨_,_,hA b,hA c,hN b,hN c,Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hxy⟩
  change f y = c at hy
  apply hc
  rcases (hpair x y).mp hxy.symm with rfl | rfl
  · exact Or.inl (hy.symm.trans (show f x = b from hx))
  · obtain ⟨w,rfl⟩ := show x ∈ range i by rw [he]; exact hx
    exact Or.inr (hy.symm.trans (eq_of_sphere_map_of_firstBettiNumber_pos hb hg w z))

end ComplexGeometry
