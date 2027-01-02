module

import ComplexGeometry.Surface.Inoue.Upper.Translation
import ComplexGeometry.Fibration.PuncturedDisc.PuncturedDiscLift
public import ComplexGeometry.Topology.Period.Character.PeriodEvaluation
public import ComplexGeometry.Analysis.HalfPlane.UpperDisc
public import ComplexGeometry.Surface.Inoue.Upper.Family.FamilyCover
import ComplexGeometry.Manifold.Covering.Lift.HolomorphicLift
import ComplexGeometry.Surface.Inoue.Upper.Height
import ComplexGeometry.Surface.Inoue.Upper.Transition
import ComplexGeometry.Surface.Kodaira.Shear.ShearLevel

/-!
# The log-height character of a covering presentation
-/

@[expose] public noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry

open InouePlane

variable {B X E I : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X]
  {C : ModelWithCorners ℂ E I} {π : X → B} {p : InouePlane × B → X}

def InouePlane.logHeight {T : Type*} (z : InouePlane × T) : ℝ := Real.log (height z.1)

namespace IsUpperFamilyCover

variable (hp : IsUpperFamilyCover C π p)
include hp

theorem period_positive_on_fiber {L : FirstHomology X →+ ℝ}
    (h : IsCoverPeriod hp.covering logHeight L) (b : B) :
    ∃ a : FirstHomology (π ⁻¹' {b}), 0 < L (FirstHomology.map
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(π ⁻¹' {b}, X)) a) := by
  obtain ⟨y, he, hy, γ, hγ⟩ := hp.exists_height_shift b base
  let x : π ⁻¹' {b} := ⟨p (base, b), hp.over _⟩
  let i : C(π ⁻¹' {b}, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let δ : Path x x :=
    { toFun t := ⟨p (γ t), hγ t⟩
      continuous_toFun := (hp.covering.continuous.comp γ.continuous).subtype_mk _
      source' := Subtype.ext (congrArg p γ.source)
      target' := Subtype.ext ((congrArg p γ.target).trans he.symm) }
  refine ⟨(hurewicz x (.of (.mk δ))).toAdd, ?_⟩
  rw [hurewicz_map]
  have hh := h.evaluate (δ.map i.continuous) γ.toContinuousMap rfl
  change 0 < L (hurewicz (i x) (.of (.mk (δ.map i.continuous)))).toAdd
  rw [hh]
  change 0 < logHeight (γ 1) - logHeight (γ 0)
  rw [γ.target, γ.source]
  exact sub_pos.mpr hy

variable [IsManifold 𝓘(ℂ, ℂ) ∞ B] [SimplyConnectedSpace B]

theorem logHeight_deck (g : deck p) :
    ∃ r : ℝ, ∀ z : InouePlane × B, logHeight (g • z) = r + logHeight z := by
  have hg := contMDiff_of_lift_models hp.chart g.val.continuous
    (show ContMDiff (𝓘(ℂ, ℂ × ℂ).prod 𝓘(ℂ, ℂ)) C ∞ (p ∘ g.val) by
      rw [show p ∘ g.val = p from g.property]
      exact hp.chart.contMDiff)
  obtain ⟨c, d, hc, ha⟩ := hp.affine_lift hp hg g.val.surjective g.property
  refine ⟨Real.log c, fun z ↦ ?_⟩
  have hh : height (g.val z).1 = c * height z.1 := by simp [height, ha z]
  exact (congrArg Real.log hh).trans (Real.log_mul hc.ne' (height_pos _).ne')

open UpperDisc

variable [LocallyPathConnectedSpace B]

theorem disc_lift_constant_height {f : disc → X} (hf : ContMDiff 𝓘(ℂ, ℂ) C ∞ f) :
    ∃ G : upper → InouePlane × B, Continuous G ∧ p ∘ G = f ∘ proj ∧
      ∀ a b, proj a = proj b → logHeight (G a) = logHeight (G b) := by
  obtain ⟨G, hg, he, ht⟩ := UpperDisc.exists_lift hp.covering hp.onto hp.chart hf
  refine ⟨G ∘ Subtype.val, ?_, funext he, ?_⟩
  · exact continuous_iff_continuousAt.mpr fun x ↦
      (hg x.val x.property).continuousAt.comp continuous_subtypeVal.continuousAt
  exact eq_of_unit_period (v := logHeight ∘ G) (hp.log_height_periodic hg ht)

theorem period_zero_disc_loop {L : FirstHomology X →+ ℝ}
    (h : IsCoverPeriod hp.covering logHeight L)
    (f : C(disc, X)) (hf : ContMDiff 𝓘(ℂ, ℂ) C ∞ f)
    (x : disc) (a : FundamentalGroup disc x) :
    L (hurewicz (f x) (FundamentalGroup.map f x a)).toAdd = 0 := by
  obtain ⟨G, hg, he, hi⟩ := hp.disc_lift_constant_height hf
  exact h.loop_vanishes UpperDisc.covering UpperDisc.onto f hg he hi x a

theorem periods_eq {q : InouePlane × B → X} (hq : IsUpperFamilyCover C π q)
    {L R : FirstHomology X →+ ℝ} (hL : IsCoverPeriod hp.covering logHeight L)
    (hR : IsCoverPeriod hq.covering logHeight R) : L = R := by
  have := hp.onto.pathConnectedSpace hp.covering.continuous
  obtain ⟨x⟩ := (inferInstance : Nonempty (InouePlane × B))
  obtain ⟨y, hy⟩ := hq.onto (p x)
  obtain ⟨F, _, hF, c, d, hc, ha⟩ := hp.exists_transition hq hy.symm
  have hh (z : InouePlane × B) : logHeight (F z) = Real.log c + logHeight z := by
    have he : height (F z).1 = c * height z.1 := by simp [height, (ha z).2]
    exact (congrArg Real.log he).trans (Real.log_mul hc.ne' (height_pos _).ne')
  ext t
  obtain ⟨a, he⟩ := (isAbelianization_hurewicz (p x)).surjective (.ofAdd t)
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  have ha' : FundamentalGroup.fromPath (.mk γ) = a := congrArg FundamentalGroup.fromPath hγ
  obtain ⟨Γ, hΓ, _⟩ := hp.covering.exists_path_lifts γ.toContinuousMap x γ.source
  let Δ := F.toHomeomorph.toContinuousMap.comp Γ
  have hΔ : q ∘ Δ = γ := by
    funext s
    exact (congrFun hF (Γ s)).trans (congrFun hΓ s)
  have ht : (hurewicz (p x) (.of (.mk γ))).toAdd = t :=
    congrArg Multiplicative.toAdd ((congrArg (hurewicz (p x)) ha').trans he)
  rw [← ht, hL.evaluate γ Γ hΓ, hR.evaluate γ Δ hΔ]
  change _ = logHeight (F (Γ 1)) - logHeight (F (Γ 0))
  rw [hh, hh, add_sub_add_left_eq_sub]

end IsUpperFamilyCover

end ComplexGeometry
