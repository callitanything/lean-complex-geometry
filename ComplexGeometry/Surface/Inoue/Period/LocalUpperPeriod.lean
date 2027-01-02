module

public import ComplexGeometry.Surface.Inoue.Upper.Branch
public import ComplexGeometry.Manifold.UpperHalfPlane.UpperAtlasPeriod
public import ComplexGeometry.Surface.Inoue.Upper.Family.FamilyPeriod
import ComplexGeometry.Surface.Inoue.Upper.Family.PatchGerm
import ComplexGeometry.Surface.Inoue.Upper.Family.PatchRestriction
import ComplexGeometry.Surface.Inoue.Upper.Height

/-!
# The log-height period of a locally covered family

All patches of a given map can be used for the computation, independently
of the branches chosen to define the continuation cover.
-/

@[expose] public noncomputable section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {B X E I : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X] {C : ModelWithCorners ℂ E I} {π : C(X, B)}

open Filter InouePlane
open scoped Topology

namespace IsLocallyUpperFamily

variable [IsManifold 𝓘(ℂ, ℂ) ∞ B] (h : IsLocallyUpperFamily C π)

/-- Any presentation over any open set of the base can be used to
compute the log height up to local additive constants. -/
theorem log_height_patch (P : UpperPatch C π) (z : InouePlane × P.base) :
    ∃ i, P.p z ∈ h.atlas.domain i ∧ ∃ r : ℝ,
      ∀ᶠ y in 𝓝 z, Real.log (h.atlas.w i (P.p y)).im = r + logHeight y := by
  let D := h.branch (P.p z)
  have hm : P.p z ∈ D.lift.source := h.mem_branch _
  have hc := P.chart.contMDiff.continuous.continuousAt (x := z)
  have he : P.p ∘ id =ᶠ[𝓝 z] D.patch.p ∘ (D.lift ∘ P.p) :=
    ((D.right_germ hm).comp_tendsto hc).symm
  obtain ⟨g, hg⟩ := P.affine_germ D.patch continuousAt_id
    ((D.localLift hm).continuousAt.comp hc) he
  refine ⟨P.p z, hm, Real.log g.a, ?_⟩
  filter_upwards [hg] with y hy
  change Real.log (D.lift (P.p y)).1.val.1.im = _
  rw [show (D.lift (P.p y)).1.val.1 = g.act y.1.val.1 from hy]
  exact g.act_log (height_pos _)

variable [PathConnectedSpace X]

def logPeriod : FirstHomology X →+ ℝ := h.atlas.logPeriod

theorem evaluate_patch (P : UpperPatch C π) {x : X} (γ : Path x x)
    (Γ : C(unitInterval, InouePlane × P.base)) (he : P.p ∘ Γ = γ) :
    h.logPeriod (hurewicz x (.of (.mk γ))).toAdd = logHeight (Γ 1) - logHeight (Γ 0) :=
  h.atlas.evaluate_local (h.log_height_patch P) γ Γ he

theorem logPeriod_positive_on_fiber (b : B) :
    ∃ a : FirstHomology (π ⁻¹' {b}), 0 < h.logPeriod (FirstHomology.map
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(π ⁻¹' {b}, X)) a) := by
  obtain ⟨P, hb⟩ := h b
  let c : P.base := ⟨b, hb⟩
  obtain ⟨y, he, hy, γ, hγ⟩ := P.isUpperFamilyCover.exists_height_shift c base
  let x : π ⁻¹' {b} := ⟨P.p (base, c), P.over _⟩
  let i : C(π ⁻¹' {b}, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let δ : Path x x :=
    { toFun t := ⟨P.p (γ t), congrArg Subtype.val (hγ t)⟩
      continuous_toFun := (P.chart.contMDiff.continuous.comp γ.continuous).subtype_mk _
      source' := Subtype.ext (congrArg P.p γ.source)
      target' := Subtype.ext ((congrArg P.p γ.target).trans (congrArg Subtype.val he.symm)) }
  refine ⟨(hurewicz x (.of (.mk δ))).toAdd, ?_⟩
  rw [hurewicz_map]
  change 0 < h.logPeriod (hurewicz (i x) (.of (.mk (δ.map i.continuous)))).toAdd
  rw [h.evaluate_patch P (δ.map i.continuous) γ.toContinuousMap rfl]
  change 0 < logHeight (γ 1) - logHeight (γ 0)
  rw [γ.target, γ.source]
  exact sub_pos.mpr hy

theorem logPeriod_ne_zero : h.logPeriod ≠ 0 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨a, ha⟩ := h.logPeriod_positive_on_fiber (π x)
  intro he
  rw [he, AddMonoidHom.zero_apply] at ha
  exact lt_irrefl _ ha

theorem logPeriod_zero_disc_loop (f : C(UpperDisc.disc, X)) (hf : ContMDiff 𝓘(ℂ, ℂ) C ∞ f)
    (x : UpperDisc.disc) (a : FundamentalGroup UpperDisc.disc x) :
    h.logPeriod (hurewicz (f x) (FundamentalGroup.map f x a)).toAdd = 0 :=
  h.atlas.logPeriod_zero_disc_loop f hf x a

theorem logPeriod_zero_disc {Y : Type} [TopologicalSpace Y] [ChartedSpace I Y]
    [PathConnectedSpace Y] {ρ : C(Y, B)} (hy : IsLocallyUpperFamily C ρ)
    (f : C(UpperDisc.disc, Y)) (hf : ContMDiff 𝓘(ℂ, ℂ) C ∞ f) :
    hy.logPeriod.comp (FirstHomology.map f) = 0 :=
  hy.atlas.logPeriod_zero_disc f hf

end IsLocallyUpperFamily

end ComplexGeometry
