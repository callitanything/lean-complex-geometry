module

import ComplexGeometry.Sheaf.Period.Gluing.IntegralPeriodRestriction
import ComplexGeometry.Sheaf.Module.Rank.FrameDense
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalIntegralMap

/-!
# Extending a constant relation between integral periods across the missing fibers
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology
open Filter Function Set IsManifold
open scoped ContDiff Manifold

namespace ComplexGeometry

open DirectImage

variable {E : Type*} {X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {U V W : Opens B}

variable {g : HolomorphicModule.onOpen (holomorphicFirstDirectImage hp) U}
  {s t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) V}
  {x y : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U}

theorem localIntegralToHolomorphic_period_of_dense (hg : HolomorphicModule.IsFrame _ g)
    (hd : Dense {a : U | a.val ∈ U ⊓ V}) (n : ℕ) (τ : ℂ)
    (hx : integralFirstRestrict _ (inf_le_left : U ⊓ V ≤ U) x =
      n • integralFirstRestrict _ (inf_le_right : U ⊓ V ≤ V) s)
    (hy : integralFirstRestrict _ (inf_le_left : U ⊓ V ≤ U) y =
      n • integralFirstRestrict _ (inf_le_right : U ⊓ V ≤ V) t)
    (hτ : (show HolomorphicFunction ℂ V from ⟨fun _ ↦ τ, contMDiff_const⟩) •
      localIntegralToHolomorphic hp V s = localIntegralToHolomorphic hp V t) :
    (show HolomorphicFunction ℂ U from ⟨fun _ ↦ τ, contMDiff_const⟩) •
      localIntegralToHolomorphic hp U x = localIntegralToHolomorphic hp U y := by
  apply hg.injective_restrict_of_dense (inf_le_left : U ⊓ V ≤ U) hd
  rw [map_smulₛₗ, ← localIntegralToHolomorphic_restrict, ← localIntegralToHolomorphic_restrict, hx, hy]
  have hc : holomorphicRestrict (inf_le_left : U ⊓ V ≤ U)
      (⟨fun _ ↦ τ, contMDiff_const⟩ : HolomorphicFunction ℂ U) =
        (⟨fun _ ↦ τ, contMDiff_const⟩ : HolomorphicFunction ℂ ↥(U ⊓ V : Opens B)) := by
    ext a
    rfl
  rw [hc]
  exact localIntegralToHolomorphic_period_restrict hp inf_le_right n τ s t hτ

end ComplexGeometry
