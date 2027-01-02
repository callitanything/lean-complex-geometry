module

import ComplexGeometry.Sheaf.Period.Integral.SectionPeriods
public import ComplexGeometry.Sheaf.Coefficient.Map.LocalIntegralMap
import ComplexGeometry.Sheaf.Module.Frame.FrameCoefficient
public import ComplexGeometry.Sheaf.Period.Gluing.IntegralPeriods

/-!
# Periods computed in the frame defined by an integral section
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

variable [T2Space X] (hpr : IsProperMap p)

variable {s : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) U}
  (hs : HolomorphicModule.IsFrame (holomorphicFirstDirectImage hp) (localIntegralToHolomorphic hp U s))

include hs in
theorem exists_integralPeriods_of_frame :
    ∃ P : IntegralPeriods (⟨p, hp.continuous⟩ : C(X, B)) hpr U,
      (∀ b : U, P.value b (integralFirstValue (⟨p, hp.continuous⟩ : C(X, B)) hpr b.val b.property s) = 1) ∧
      ∀ {V : Opens B} (e : V ≤ U) (t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) V),
        P.period e t • localIntegralToHolomorphic hp V (integralFirstRestrict _ e s) =
          localIntegralToHolomorphic hp V t := by
  let φ : ∀ {V : Opens B}, V ≤ U →
      integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) V →+ HolomorphicFunction ℂ V :=
    fun e ↦ (hs.coeff e).toAddEquiv.toAddMonoidHom.comp (localIntegralToHolomorphic hp _)
  have hφ : ∀ {V W : Opens B} (e : V ≤ U) (i : W ≤ V)
      (t : integralFirstSections (⟨p, hp.continuous⟩ : C(X, B)) V),
      φ (i.trans e) (integralFirstRestrict _ i t) = holomorphicRestrict i (φ e t) := by
    intro V W e i t
    change hs.coeff (i.trans e) (localIntegralToHolomorphic hp W (integralFirstRestrict _ i t)) = _
    rw [localIntegralToHolomorphic_restrict, hs.coeff_restrict]
    rfl
  obtain ⟨P, hP⟩ := exists_integralPeriods_of_sections (hp := hpr) φ hφ
  refine ⟨P, ?_, ?_⟩
  · intro b
    have he := congrArg (fun f : HolomorphicFunction ℂ U ↦ f b) (hP (le_refl U) s)
    change P.value b (integralFirstValue _ hpr b.val b.property s) =
      hs.coeff (le_refl U) (localIntegralToHolomorphic hp U s) b at he
    rw [he]
    have hh := hs.coeff_frame (le_refl U)
    rw [HolomorphicModule.restrict_self] at hh
    rw [hh]
    rfl
  · intro V e t
    rw [hP, localIntegralToHolomorphic_restrict]
    exact hs.coeff_smul_frame e (localIntegralToHolomorphic hp V t)

end ComplexGeometry
