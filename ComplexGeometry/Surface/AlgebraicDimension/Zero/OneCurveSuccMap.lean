module
public import ComplexGeometry.Curve.Point.Kernel
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.ReduceModChar
import ComplexGeometry.LineBundle.Frame.FrameIso

/-!
# Successive section maps on cohomology
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module CategoryTheory
open scoped ContDiff Manifold Topology
namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
    [T2Space X] [CompactSpace X] [ConnectedSpace X] in
/-- The successor section map factors through multiplication by the section. -/
theorem exists_powerSection_succ_factor (m : ℕ) :
    ∃ e : (F.homLine (F.power (m + 1 : ℕ))).Iso (F.power m),
      (contractSection s (F.power (m + 1 : ℕ))).comp
        (e.symm.hom.comp ((F.power m).sectionsEquivHom (F.powSection s m))) =
          (F.power (m + 1 : ℕ)).sectionsEquivHom (F.powSection s (m + 1)) := by
  let K := F.power (m + 1 : ℕ)
  let J := F.power m
  let e : (F.homLine K).Iso J := isoOfFactorEq _ _ (by
    intro x
    filter_upwards [((F.domain (F.indexAt x)).isOpen.mem_nhds (F.mem_domain x))] with y hy
    have hn := F.factor_ne_zero (F.mem_domain y) hy
    simp only [K,J,homLine,tensor,power,zpow_neg_one,zpow_natCast, Nat.cast_add, Nat.cast_one,
      zpow_add₀ hn,zpow_one]
    field_simp)
  let b : (trivial E X).Hom (F.homLine K) :=
    e.symm.hom.comp (J.sectionsEquivHom (F.powSection s m))
  have hm : (contractSection s K).comp b = K.sectionsEquivHom (F.powSection s (m + 1)) := by
    apply Subtype.ext
    funext x
    simp [b,e,Hom.comp_apply,contractSection_apply,Iso.symm_hom_apply,isoOfFactorEq,
      sectionsEquivHom,powSection_apply,pow_succ,mul_comm]
  exact ⟨e,hm⟩

end ComplexGeometry.LineCocycle
