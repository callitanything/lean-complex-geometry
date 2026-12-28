module

public import ComplexGeometry.Surfaces.EllipticIsogeny
public import ComplexGeometry.Surfaces.Albanese
public import ComplexGeometry.Surfaces.TorusAffine

/-!
# The isogeny and translation determined by a nonconstant map to an elliptic curve
-/

public section

open Function Set Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]
  {B K : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology K] [IsZLattice ℝ K]
  {p : Y → EllipticQuotient B} (hp : IsAlbaneseMap.{0} E p)
  {f : Y → EllipticQuotient K} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f)
  (hn : ∃ x y, f x ≠ f y)

include hp hf hn

theorem IsAlbaneseMap.existsUnique_isogeny :
    ∃! a : (EllipticQuotient B →+ EllipticQuotient K) × EllipticQuotient K,
      IsEllipticIsogeny a.1 ∧ IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ a.1 ∧
        ∀ x, f x = a.1 (p x) + a.2 := by
  let : IsZLattice ℝ B := hp.1
  obtain ⟨a, ⟨ha, he⟩, huniq⟩ := hp.2.2 ℂ K f hf
  have hne : a.1 ≠ 0 := by
    intro hz
    obtain ⟨x, y, hxy⟩ := hn
    apply hxy
    rw [he x, he y, hz]
    simp
  obtain ⟨hisog, hlocal⟩ := isEllipticIsogeny_of_ne_zero ha hne
  refine ⟨a, ⟨hisog, hlocal, he⟩, ?_⟩
  intro b hb
  exact huniq b ⟨hb.1.2.2.1, hb.2.2⟩

theorem IsAlbaneseMap.surjective_mfderiv_ellipticMap
    (y : Y) (hs : Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y)) :
    Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) f y) := by
  let : IsZLattice ℝ B := hp.1
  obtain ⟨a, ⟨_, hlocal, he⟩, _⟩ := hp.existsUnique_isogeny hf hn
  let T : EllipticQuotient B → EllipticQuotient K := fun z ↦ a.1 z + a.2
  have hT : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ T :=
    fun z ↦ (hlocal z).comp _ _ (isLocalDiffeomorph_torus_add K a.2 (a.1 z))
  have hcomp : f = T ∘ p := funext he
  have hd := mfderiv_comp y ((hT (p y)).mdifferentiableAt (by simp))
    ((hp.2.1 y).mdifferentiableAt (by simp))
  have hTsur : Surjective (mfderiv 𝓘(ℂ) 𝓘(ℂ) T (p y)) :=
    ((hT (p y)).mfderivToContinuousLinearEquiv (by simp)).surjective
  rw [hcomp, hd]
  exact hTsur.comp hs

end ComplexGeometry
