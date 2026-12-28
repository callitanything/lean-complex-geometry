module

public import ComplexGeometry.Manifold.Embedding.EmbeddedDifferential
public import ComplexGeometry.Fibration.RegularFibre.LevelChart
public import ComplexGeometry.Fibration.Adjunction.FibreAdjunction

/-!
# The complex manifold of a regular fibre

The level set has its original subspace topology. The atlas, manifold
instance and adjunction isomorphism are defined even for an empty fibre.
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
def regularFibreAtlas (e : E ≃ₗ[ℂ] F × D) (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, D) ∞ p)
    (b : B) (hy : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) :
    EmbeddedAtlas F E (p ⁻¹' {b}) := by
  classical
  choose C hC using fun x : p ⁻¹' {b} ↦ exists_submersionChart e hp (hy x.val x.property) x.property
  exact ⟨fun x ↦ (C x).levelChart, fun x ↦ hC x⟩

/-- Adjunction with the intrinsic complex structure of a regular fibre. -/
def regularFibreAdjunction :
    let A := regularFibreAtlas e hp b hy
    letI := A.chartedSpace
    letI := A.isManifold
    ((canonicalLine E M).pullback A.contMDiff_val).Iso (canonicalLine F ↥(p ⁻¹' {b})) :=
  let A := regularFibreAtlas e hp b hy
  letI := A.chartedSpace
  letI := A.isManifold
  fibreAdjunction e A.contMDiff_val hp (b := b)
    (fun x ↦ x.property) (regularFibreAtlas e hp b hy).injective_mfderiv_val
    (fun x ↦ hy x.val x.property)

/-- Restriction of sections of integral canonical powers to a regular fibre. -/
def regularFibreRestriction (m : ℤ) :
    let A := regularFibreAtlas e hp b hy
    letI := A.chartedSpace
    letI := A.isManifold
    canonicalPower E M m →ₗ[ℂ] canonicalPower F ↥(p ⁻¹' {b}) m :=
  let A := regularFibreAtlas e hp b hy
  letI := A.chartedSpace
  letI := A.isManifold
  restrictToFibre e A.contMDiff_val hp (b := b)
    (fun x ↦ x.property) (regularFibreAtlas e hp b hy).injective_mfderiv_val
    (fun x ↦ hy x.val x.property) m

theorem regularFibreRestriction_ne_zero_iff (m : ℤ) (s : canonicalPower E M m)
    (x : ↥(p ⁻¹' {b})) :
    (regularFibreRestriction e hp b hy m s).val x ≠ 0 ↔ s.val x.val ≠ 0 := by
  let A := regularFibreAtlas e hp b hy
  let := A.chartedSpace
  let := A.isManifold
  exact restrictToFibre_ne_zero_iff e A.contMDiff_val hp (fun x ↦ x.property)
    A.injective_mfderiv_val (fun x ↦ hy x.val x.property) m s x

/-- Canonical order of the fibre of a holomorphic submersion. -/
def fibreOrder (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, D) p x)) (c : B) : ℕ :=
  (regularFibreAtlas e hp c (fun x _ ↦ hd x)).order

end ComplexGeometry
