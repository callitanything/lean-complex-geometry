module

public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Manifold.Chart.ManifoldContractibleBasis

/-!
# The map from locally constant to holomorphic functions

An additive homomorphism from any discrete coefficient group to the
complex numbers induces a morphism of sheaves.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

variable {E F : Type*} {M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] {f : M → N}
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

variable (E M)

/-- A locally constant additive coefficient is holomorphic in every chart. -/
theorem contMDiff_of_locallyConstant {g : M → G} (hg : IsLocallyConstant g) (φ : G →+ ℂ) :
    ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (φ ∘ g) := by
  intro x
  apply (contMDiffAt_const (c := φ (g x))).congr_of_eventuallyEq
  filter_upwards [(IsLocallyConstant.iff_eventually_eq g).mp hg x] with y hy
  simp [hy]

/-- The map on sheaves extending an additive coefficient homomorphism. -/
def constantToHolomorphic (φ : G →+ ℂ) :
    GX (TopCat.of M) G ⟶ holomorphicAdditiveSheaf E M where
  hom := {
    app := fun U ↦ AddCommGrpCat.ofHom {
      toFun := fun s ↦ (⟨φ ∘ s.val, contMDiff_of_locallyConstant E (U.unop : Opens M)
        s.property φ⟩ : HolomorphicFunction E (U.unop : Opens M))
      map_zero' := by
        change (_ : HolomorphicFunction E (U.unop : Opens M)) = _
        ext x
        change φ 0 = 0
        exact φ.map_zero
      map_add' := by
        intro a b
        change (_ : HolomorphicFunction E (U.unop : Opens M)) = _
        ext x
        change φ (a.val x + b.val x) = φ (a.val x) + φ (b.val x)
        exact φ.map_add _ _
    }
    naturality := by
      intro U V i
      ext s
      change (_ : HolomorphicFunction E (V.unop : Opens M)) = _
      ext x
      rfl
  }

theorem constantToHolomorphic_app (φ : G →+ ℂ) (U : Opens M)
    (s : (GX (TopCat.of M) G).obj.obj (op U)) (x : U) :
    (show HolomorphicFunction E U from (constantToHolomorphic E M φ).hom.app (op U) s) x =
      φ (s.val x) := by
  rfl

theorem constantToHolomorphic_comp (ψ : H →ₗ[ℤ] G) (φ : G →+ ℂ) :
    coefficient (TopCat.of M) ψ ≫ constantToHolomorphic E M φ =
      constantToHolomorphic E M (φ.comp ψ.toAddMonoidHom) := by
  ext U s
  change (_ : HolomorphicFunction E (U.unop : Opens M)) = _
  ext x
  rfl

variable {E M} in
theorem constantToHolomorphic_natural (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ f) (φ : G →+ ℂ) :
    constantToHolomorphic F N φ ≫ holomorphicAdditiveMap hf =
      BaseMap.constant (TopCat.ofHom ⟨f, hf.continuous⟩) G ≫
        (BaseMap.push (TopCat.ofHom ⟨f, hf.continuous⟩)).map (constantToHolomorphic E M φ) := by
  ext U s
  change (_ : HolomorphicFunction E (Opens.comap ⟨f, hf.continuous⟩ U.unop)) = _
  ext x
  rfl

end ComplexGeometry
