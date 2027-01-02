module

public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Torus.Albanese.Basic
public import ComplexGeometry.Torus.EllipticCurve.Isogeny
import ComplexGeometry.Fibration.Connected.GeneralFibers
import ComplexGeometry.Surface.Bielliptic.Albanese.Isogeny

/-!
# Factorization through an elliptic Albanese map
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E : Type*} {Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]
  {K : Submodule ℤ ℂ} [DiscreteTopology K]

/-- The map is the composite of an Albanese submersion onto an elliptic
curve, an isogeny and a translation. -/
def FactorsThroughEllipticAlbanese (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E Y]
    (f : Y → EllipticQuotient K) : Prop :=
  ∃ (B : Submodule ℤ ℂ) (_ : DiscreteTopology B) (_ : IsZLattice ℝ B)
    (p : Y → EllipticQuotient B) (q : EllipticQuotient B →+ EllipticQuotient K)
    (a : EllipticQuotient K),
    IsAlbaneseMap.{0} E p ∧ Surjective p ∧ (∀ y, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y)) ∧
    IsEllipticIsogeny q ∧ ∀ y, f y = q (p y) + a

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ Y] [IsZLattice ℝ K]

theorem IsBiellipticSurface.factorsThroughEllipticAlbanese (h : IsBiellipticSurface E Y)
    {f : Y → EllipticQuotient K} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f) (hs : Surjective f) :
    FactorsThroughEllipticAlbanese E f := by
  let : Infinite (EllipticQuotient K) := infinite_curve (EllipticQuotient K)
  obtain ⟨u, v, huv⟩ := exists_pair_ne (EllipticQuotient K)
  obtain ⟨x, rfl⟩ := hs u
  obtain ⟨y, rfl⟩ := hs v
  obtain ⟨B, hB, hlat, p, q, a, hp, hsurj, hd, hq, he, _⟩ :=
    h.exists_isogeny_factorization hf ⟨x, y, huv⟩
  exact ⟨B, hB, hlat, p, q, a, hp, hsurj, hd, hq, he⟩

end ComplexGeometry
