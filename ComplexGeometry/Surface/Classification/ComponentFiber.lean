module

public import ComplexGeometry.Fibration.FiberCover.ComponentFiberEquiv
public import ComplexGeometry.Surface.TorusCover.TorusComponent
public import ComplexGeometry.Torus.Basic
public import TauCeti.Geometry.Manifold.Instances.Quotient
public import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
public import ComplexGeometry.Surface.Classification.CanonicalComponent
public import ComplexGeometry.Surface.Kodaira.Ascent
public import ComplexGeometry.Surface.Kodaira.Group.Fundamental
public import ComplexGeometry.Surface.Kodaira.Tower
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
public import TauCeti.Topology.Algebra.ConstMulAction
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
public import Mathlib.Analysis.RCLike.Lemmas
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The surface over a regular fiber of the base family

Identify the surface on the actual level set of the composite map.
Here preconnectedness is needed to obtain one root component.
-/

public section

open Function Module Set IsManifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F D E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

variable {M B : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace B] [ChartedSpace D B] [IsManifold 𝓘(ℂ, D) ∞ B]

variable (e : E ≃ₗ[ℂ] F × D) {p : M → B}
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

variable {U : Opens B} (c : U)
  {n : ℕ} {s : canonicalPower E (fiberTube hp.continuous U) n}
  {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

variable [T2Space M] [ConnectedSpace (fiberTube hp.continuous U)]
  [ConnectedSpace ↥(p ⁻¹' {c.val})]

theorem canonicalOrder_componentFiber
    (hconn : IsPreconnected ((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c})) :
    let A := regularFiberAtlas e hp c.val (fun x _ ↦ hd x)
    letI := A.chartedSpace
    letI := A.isManifold
    let C := componentFiberAtlas e hp hd c a
    letI := C.chartedSpace
    letI := C.isManifold
    canonicalOrder F ↥((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c}) = 1 := by
  let A := regularFiberAtlas e hp c.val (fun x _ ↦ hd x)
  let := A.chartedSpace
  let := A.isManifold
  let C := componentFiberAtlas e hp hd c a
  let := C.chartedSpace
  let := C.isManifold
  obtain ⟨z, _, g, hg⟩ := exists_componentFiberEquiv e hp hd c a hconn
  apply Nat.eq_one_of_dvd_one
  simpa [z.canonicalOrder_component] using canonicalOrder_dvd_of_localDiffeomorph g.symm.isLocalDiffeomorph

theorem primaryCover_componentFiberBase
    (hconn : IsPreconnected ((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c})) :
    let A := regularFiberAtlas e hp c.val (fun x _ ↦ hd x)
    letI := A.chartedSpace
    letI := A.isManifold
    let C := componentFiberAtlas e hp hd c a
    letI := C.chartedSpace
    letI := C.isManifold
    IsPrimaryKodairaSurface F ↥(p ⁻¹' {c.val}) ∨
      IsSecondaryKodairaSurface F ↥(p ⁻¹' {c.val}) →
        IsPrimaryKodairaCover F (componentFiberBase hp c a) := by
  dsimp only
  intro h
  let A := regularFiberAtlas e hp c.val (fun x _ ↦ hd x)
  let := A.chartedSpace
  let := A.isManifold
  let C := componentFiberAtlas e hp hd c a
  let := C.chartedSpace
  let := C.isManifold
  obtain ⟨z, _, g, hg⟩ := exists_componentFiberEquiv e hp hd c a hconn
  have hz := z.primary_component h
  let := hz.1.compact
  let : CompactSpace ↥((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c}) :=
    g.surjective.compactSpace g.continuous
  let : ConnectedSpace ↥((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c}) :=
    g.surjective.connectedSpace g.continuous
  have ht := hz.of_compact_localDiffeomorph g.symm.isLocalDiffeomorph
  have he : componentFiberBase hp c a = z.componentBase ∘ g.symm := by
    funext x
    simpa using hg (g.symm x)
  refine ⟨ht, ?_, ?_⟩
  · rw [he]
    exact fun x ↦ (g.symm.isLocalDiffeomorph x).comp _ _ (z.isLocalDiffeomorph_componentBase _)
  · rw [he]
    exact z.surjective_componentBase.comp g.symm.surjective

theorem torus_componentFiber
    (hconn : IsPreconnected ((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c})) :
    let A := regularFiberAtlas e hp c.val (fun x _ ↦ hd x)
    letI := A.chartedSpace
    letI := A.isManifold
    let C := componentFiberAtlas e hp hd c a
    letI := C.chartedSpace
    letI := C.isManifold
    HasTorusCover F ↥(p ⁻¹' {c.val}) → finrank ℂ F = 2 →
      IsComplexTorus F ↥((tubeProjection hp.continuous U ∘ a.componentBase) ⁻¹' {c}) := by
  dsimp only
  intro h hF
  let A := regularFiberAtlas e hp c.val (fun x _ ↦ hd x)
  let := A.chartedSpace
  let := A.isManifold
  let C := componentFiberAtlas e hp hd c a
  let := C.chartedSpace
  let := C.isManifold
  obtain ⟨z, _, g, hg⟩ := exists_componentFiberEquiv e hp hd c a hconn
  obtain ⟨L, hL, hl, ⟨t⟩⟩ := z.torus_component h hF
  exact ⟨L, hL, hl, ⟨t.trans g⟩⟩

end ComplexGeometry
