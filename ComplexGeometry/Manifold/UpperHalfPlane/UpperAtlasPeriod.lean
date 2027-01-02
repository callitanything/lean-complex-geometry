module

public import ComplexGeometry.Manifold.UpperHalfPlane.UpperDeveloping
public import ComplexGeometry.Analysis.HalfPlane.UpperDisc
public import ComplexGeometry.Topology.Period.Character.PeriodEvaluation
import ComplexGeometry.Fibration.PuncturedDisc.PuncturedDiscLift
import ComplexGeometry.Manifold.UpperHalfPlane.DiscDeveloping
import ComplexGeometry.Topology.Period.Character.CoverPeriod
import ComplexGeometry.Topology.Period.Path.LocalPeriod

/-!
# Periods of a holomorphic upper half-plane atlas

The continuation cover need not be connected. No global branches of the
coordinates or simply connected parameter space are required.
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped Topology Manifold ContDiff

namespace ComplexGeometry.UpperAtlas

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] {C : ModelWithCorners ℂ E I}

section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace I X] [PathConnectedSpace X]
  (D : UpperAtlas C X)

theorem existsUnique_logPeriod :
    ∃! L : FirstHomology X →+ ℝ, IsCoverPeriod D.quotient.isCoveringMap D.potential L :=
  existsUnique_cover_period D.quotient (fun g ↦ ⟨_, D.potential_smul g⟩)

def logPeriod : FirstHomology X →+ ℝ := D.existsUnique_logPeriod.choose

theorem isCoverPeriod : IsCoverPeriod D.quotient.isCoveringMap D.potential D.logPeriod :=
  D.existsUnique_logPeriod.choose_spec.1

/-- Evaluate the character on a loop by carrying any compatible local
potential along the path. The auxiliary space can be a cover of just a
neighborhood of that path. -/
theorem evaluate_local {Z : Type*} [TopologicalSpace Z] {q : Z → X} {v : Z → ℝ}
    (hd : ∀ z, ∃ i, q z ∈ D.domain i ∧ ∃ r : ℝ,
      ∀ᶠ y in 𝓝 z, Real.log (D.w i (q y)).im = r + v y)
    {x : X} (γ : Path x x) (Γ : C(unitInterval, Z)) (he : q ∘ Γ = γ) :
    D.logPeriod (hurewicz x (.of (.mk γ))).toAdd = v (Γ 1) - v (Γ 0) := by
  apply D.isCoverPeriod.evaluate_local D.quotient.surjective _ γ Γ he
  intro t z he'
  obtain ⟨i, hi, r, hr⟩ := hd z
  obtain ⟨s, hs⟩ := D.potential_local t (i := i) (he' ▸ hi)
  refine ⟨s + r, ?_⟩
  filter_upwards [continuousAt_fst.eventually hs, continuousAt_snd.eventually hr] with ab ha hb
  intro hab
  rw [ha, hab, hb, add_assoc]

/-- The character agrees with that of any compatible regular cover. -/
theorem logPeriod_eq_of_cover {Z G : Type*} [TopologicalSpace Z] [Group G] [MulAction G Z]
    {q : Z → X} (hq : IsQuotientCoveringMap q G) {v : Z → ℝ} {L : FirstHomology X →+ ℝ}
    (hL : IsCoverPeriod hq.isCoveringMap v L)
    (hd : ∀ z, ∃ i, q z ∈ D.domain i ∧ ∃ r : ℝ,
      ∀ᶠ y in 𝓝 z, Real.log (D.w i (q y)).im = r + v y) :
    D.logPeriod = L := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨z, hz⟩ := hq.surjective x
  ext t
  obtain ⟨a, ha⟩ := (isAbelianization_hurewicz x).surjective (.ofAdd t)
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  have ha' : FundamentalGroup.fromPath (.mk γ) = a := congrArg FundamentalGroup.fromPath hγ
  have ht : (hurewicz x (.of (.mk γ))).toAdd = t :=
    congrArg Multiplicative.toAdd ((congrArg (hurewicz x) ha').trans ha)
  obtain ⟨Γ, hΓ, _⟩ := hq.isCoveringMap.exists_path_lifts γ.toContinuousMap z
    (γ.source.trans hz.symm)
  rw [← ht, D.evaluate_local hd γ Γ hΓ, hL.evaluate γ Γ hΓ]

omit [PathConnectedSpace X] in
theorem disc_lift_constant_height {f : UpperDisc.disc → X} (hf : ContMDiff 𝓘(ℂ, ℂ) C ∞ f) :
    ∃ F : UpperDisc.upper → D.Total, Continuous F ∧ D.proj ∘ F = f ∘ UpperDisc.proj ∧
      ∀ x y, UpperDisc.proj x = UpperDisc.proj y → D.potential (F x) = D.potential (F y) :=
  UpperDisc.lift_constant_log_height D.quotient D.develop D.develop_pos
    (fun g ↦ ⟨_, _, g.pos, D.develop_smul g⟩) D.develop_holomorphic hf

theorem logPeriod_zero_disc_loop (f : C(UpperDisc.disc, X)) (hf : ContMDiff 𝓘(ℂ, ℂ) C ∞ f)
    (x : UpperDisc.disc) (a : FundamentalGroup UpperDisc.disc x) :
    D.logPeriod (hurewicz (f x) (FundamentalGroup.map f x a)).toAdd = 0 := by
  obtain ⟨G, hg, he, hi⟩ := D.disc_lift_constant_height hf
  exact D.isCoverPeriod.loop_vanishes UpperDisc.covering UpperDisc.onto f hg he hi x a

end

theorem logPeriod_zero_disc {X : Type} [TopologicalSpace X] [ChartedSpace I X]
    [PathConnectedSpace X] (D : UpperAtlas C X)
    (f : C(UpperDisc.disc, X)) (hf : ContMDiff 𝓘(ℂ, ℂ) C ∞ f) :
    D.logPeriod.comp (FirstHomology.map f) = 0 := by
  obtain ⟨G, hg, he, hi⟩ := D.disc_lift_constant_height hf
  exact D.isCoverPeriod.pullback_zero UpperDisc.covering UpperDisc.onto f hg he hi

end ComplexGeometry.UpperAtlas
