module

import ComplexGeometry.Surface.Bielliptic.Albanese.AlbaneseMap
import ComplexGeometry.Torus.Albanese.Isogeny
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Torus.Albanese.Basic
public import ComplexGeometry.Torus.EllipticCurve.Isogeny

/-!
# Holomorphic maps from bi-elliptic surfaces to elliptic curves
-/

public section

open Function Set Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ Y]

theorem IsBiellipticSurface.exists_isogeny_factorization
    (h : IsBiellipticSurface E Y) {K : Submodule ℤ ℂ} [DiscreteTopology K] [IsZLattice ℝ K]
    {f : Y → EllipticQuotient K} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f)
    (hn : ∃ x y, f x ≠ f y) :
    ∃ (B : Submodule ℤ ℂ) (_ : DiscreteTopology B) (_ : IsZLattice ℝ B)
      (p : Y → EllipticQuotient B) (q : EllipticQuotient B →+ EllipticQuotient K)
      (a : EllipticQuotient K),
      IsAlbaneseMap.{0} E p ∧ Surjective p ∧ (∀ y, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y)) ∧
      IsEllipticIsogeny q ∧ (∀ y, f y = q (p y) + a) ∧
      ∀ y, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) f y) := by
  obtain ⟨B, hB, hlat, p, hp, hsurj, hdp⟩ := h.exists_albaneseMap.{0}
  let : DiscreteTopology B := hB
  let : IsZLattice ℝ B := hlat
  obtain ⟨a, ⟨hisog, _, he⟩, _⟩ := hp.existsUnique_isogeny hf hn
  exact ⟨B, hB, hlat, p, a.1, a.2, hp, hsurj, hdp, hisog, he,
    fun y ↦ hp.surjective_mfderiv_ellipticMap hf hn y (hdp y)⟩

end ComplexGeometry
