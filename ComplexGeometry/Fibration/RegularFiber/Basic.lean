module

public import ComplexGeometry.Manifold.Embedding.EmbeddedDifferential
public import ComplexGeometry.Fibration.RegularFiber.LevelChart
public import ComplexGeometry.Fibration.Adjunction.FiberAdjunction

/-!
# The complex manifold of a regular fiber

The level set has its original subspace topology. The atlas, manifold
instance and adjunction isomorphism are defined even for an empty fiber.
-/

@[expose] public noncomputable section

open Function Module Set IsManifold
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
  (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p) (b : B)
  (hy : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x))

/-- Holomorphic coordinates on the level set of a regular value. -/
def regularFiberAtlas (e : E ≃ₗ[ℂ] F × D) (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
    (b : B) (hy : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) :
    EmbeddedAtlas F E (p ⁻¹' {b}) := by
  classical
  choose C hC using fun x : p ⁻¹' {b} ↦ exists_submersionChart e hp (hy x.val x.property) x.property
  exact ⟨fun x ↦ (C x).levelChart, fun x ↦ hC x⟩

/-- Adjunction with the intrinsic complex structure of a regular fiber. -/
def regularFiberAdjunction :
    let A := regularFiberAtlas e hp b hy
    letI := A.chartedSpace
    letI := A.isManifold
    ((canonicalLine E M).pullback A.contMDiff_val).Iso (canonicalLine F ↥(p ⁻¹' {b})) :=
  let A := regularFiberAtlas e hp b hy
  letI := A.chartedSpace
  letI := A.isManifold
  fiberAdjunction e A.contMDiff_val hp (b := b)
    (fun x ↦ x.property) (regularFiberAtlas e hp b hy).injective_mfderiv_val
    (fun x ↦ hy x.val x.property)

/-- Restriction of sections of integral canonical powers to a regular fiber. -/
def regularFiberRestriction (m : ℤ) :
    let A := regularFiberAtlas e hp b hy
    letI := A.chartedSpace
    letI := A.isManifold
    canonicalPower E M m →ₗ[ℂ] canonicalPower F ↥(p ⁻¹' {b}) m :=
  let A := regularFiberAtlas e hp b hy
  letI := A.chartedSpace
  letI := A.isManifold
  restrictToFiber e A.contMDiff_val hp (b := b)
    (fun x ↦ x.property) (regularFiberAtlas e hp b hy).injective_mfderiv_val
    (fun x ↦ hy x.val x.property) m

theorem regularFiberRestriction_ne_zero_iff (m : ℤ) (s : canonicalPower E M m)
    (x : ↥(p ⁻¹' {b})) :
    (regularFiberRestriction e hp b hy m s).val x ≠ 0 ↔ s.val x.val ≠ 0 := by
  let A := regularFiberAtlas e hp b hy
  let := A.chartedSpace
  let := A.isManifold
  exact restrictToFiber_ne_zero_iff e A.contMDiff_val hp (fun x ↦ x.property)
    A.injective_mfderiv_val (fun x ↦ hy x.val x.property) m s x

/-- Canonical order of the fiber of a holomorphic submersion. -/
def fiberOrder (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) (c : B) : ℕ :=
  (regularFiberAtlas e hp c (fun x _ ↦ hd x)).order

end ComplexGeometry
