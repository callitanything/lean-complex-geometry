module

public import ComplexGeometry.AnalyticSet.Complement.AnalyticComplement
import ComplexGeometry.AnalyticSet.Period.AnalyticPeriod
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import ComplexGeometry.AnalyticSet.Period.DiscPeriodTest
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Extending periods across arbitrary analytic zero sets

Line tests on the chart image replace a stratification of the boundary.
-/

public section

open Function Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {R : Type*} [AddCommGroup R]

variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [CompleteSpace F] {U : Opens X} {L : FirstHomology U →+ R}

/-- Test discs that are straight in a single chart. The center is
outside the open set, and the rest of the disc lies in the open set. -/
@[expose] def ZeroOnChartDiscs (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] {U : Opens X} (L : FirstHomology U →+ R) : Prop :=
  ∀ p : X, ∀ x ∈ (chartAt E p).target, (chartAt E p).symm x ∉ U →
    ∀ (v : E) (j : C(UpperDisc.disc,U)), ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j →
    (∀ t : UpperDisc.disc, t.val • v + x ∈ (chartAt E p).target) →
    (∀ t, (j t).val = (chartAt E p).symm (t.val • v + x)) →
    ∀ b, ∀ a : FundamentalGroup UpperDisc.disc b,
      L (hurewicz (j b) (FundamentalGroup.map j b a)).toAdd = 0

omit [IsManifold 𝓘(ℂ, E) ∞ X] in
theorem ZeroOnPuncturedDiscs.chartDiscs (hd : ZeroOnPuncturedDiscs 𝓘(ℂ,E) L) :
    ZeroOnChartDiscs E L :=
  fun _ _ _ _ _ j hj _ _ ↦ hd j hj

private theorem zero_of_chart_loop {Y A : Type*} [TopologicalSpace Y] [TopologicalSpace A]
    {M : FirstHomology Y →+ R} {y : Y} {a : A} (γ : Path y y) (δ : Path a a)
    (i : C(A, Y)) (he : ∀ t, i (δ t) = γ t)
    (hz : M (hurewicz (i a) (.of (.mk (δ.map i.continuous)))).toAdd = 0) :
    M (hurewicz y (.of (.mk γ))).toAdd = 0 := by
  have hy : i a = y := by simpa using he 0
  subst y
  rw [show γ = δ.map i.continuous from Path.ext (funext fun t ↦ (he t).symm)]
  exact hz

namespace IsAnalyticComplement

variable (h : IsAnalyticComplement E F U)
include h

theorem locallyZero_of_chartDiscs (hp : HasPeriodPotential L)
    (hd : ZeroOnChartDiscs E L) : LocallyZeroPeriod (U : Set X) L := by
  apply hp.locallyZero_of_complement U.isOpen
  intro x hx
  let e := chartAt E x
  obtain ⟨V, g, hm, hc, hv, hg, he⟩ := h.exists_ball hx
  let W := e.source ∩ e ⁻¹' (V : Set E)
  have hW : W ∈ 𝓝 x :=
    (e.isOpen_inter_preimage V.isOpen).mem_nhds ⟨mem_chart_source E x, hm⟩
  let A : Opens E := ⟨(V : Set E) ∩ (e.target ∩ e.symm ⁻¹' (U : Set X)),
    V.isOpen.inter (e.isOpen_inter_preimage_symm U.isOpen)⟩
  have ha (t : E) : t ∈ A ↔ t ∈ V ∧ g t ≠ 0 :=
    ⟨fun h ↦ ⟨h.1, (he _ h.1).mp h.2.2⟩,
      fun h ↦ ⟨h.1, hv h.1, (he _ h.1).mpr h.2⟩⟩
  let i : C(A, U) := ⟨fun t ↦ ⟨e.symm t.val, t.property.2.2⟩,
    (e.continuousOn_symm.comp_continuous continuous_subtypeVal
      (fun t : A ↦ t.property.2.1)).subtype_mk _⟩
  have hi : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ i := by
    apply (ContMDiff.subtypeVal_comp_iff U _).mp
    exact contMDiffOn_chart_symm.comp_contMDiff contMDiff_subtypeVal (fun t ↦ t.property.2.1)
  refine ⟨W, hW, fun y γ hγ ↦ ?_⟩
  have hmem (z : U) (hz : z.val ∈ W) : e z.val ∈ A :=
    ⟨hz.2, e.map_source hz.1, show e.symm (e z.val) ∈ U by
      rw [e.left_inv hz.1]; exact z.property⟩
  let a : A := ⟨e y.val, hmem y (γ.source ▸ hγ 0)⟩
  let δ : Path a a :=
    { toFun := fun t ↦ ⟨e (γ t).val, hmem _ (hγ t)⟩
      continuous_toFun := (e.continuousOn.comp_continuous
        (continuous_subtypeVal.comp γ.continuous) (fun t ↦ (hγ t).1)).subtype_mk _
      source' := Subtype.ext (congrArg (e ∘ Subtype.val) γ.source)
      target' := Subtype.ext (congrArg (e ∘ Subtype.val) γ.target) }
  refine zero_of_chart_loop γ δ i (fun t ↦ Subtype.ext (e.left_inv (hγ t).1))
    (ZeroOnAffineDiscs.zero_on_convex hp hc hg ha i ?_ a δ)
  intro c hcV hcA v j hj hjv
  refine hd x c (hv hcV) (fun hh ↦ hcA ⟨hcV,hv hcV,hh⟩) v (i.comp j) (hi.comp hj) ?_ ?_
  · intro t
    rw [← hjv]
    exact (j t).property.2.1
  · intro t
    exact congrArg e.symm (hjv t)

theorem locallyZero (hp : HasPeriodPotential L)
    (hd : ZeroOnPuncturedDiscs 𝓘(ℂ, E) L) : LocallyZeroPeriod (U : Set X) L :=
  h.locallyZero_of_chartDiscs hp hd.chartDiscs

variable [ConnectedSpace X]

/-- A character vanishing on holomorphic punctured discs extends
across an arbitrary proper analytic subset. -/
theorem exists_extension (hn : (U : Set X).Nonempty)
    (hp : HasPeriodPotential L) (hd : ZeroOnPuncturedDiscs 𝓘(ℂ, E) L) :
    ∃ M : FirstHomology X →+ R, HasPeriodPotential M ∧
      M.comp (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))) = L := by
  have := ChartedSpace.locallyPathConnectedSpace E X
  have : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  have : LocallyPathConnectedSpace U := U.isOpen.locallyPathConnectedSpace
  exact hp.exists_extension (h.connectedTrace hn) (h.locallyZero hp hd)

theorem exists_extension_logPeriod [PathConnectedSpace U] (D : UpperAtlas 𝓘(ℂ, E) U) :
    ∃ M : FirstHomology X →+ ℝ, HasPeriodPotential M ∧
      M.comp (FirstHomology.map (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, X))) = D.logPeriod :=
  h.exists_extension (Set.nonempty_coe_sort.mp inferInstance)
    D.hasPeriodPotential D.zeroOnPuncturedDiscs

end IsAnalyticComplement

end ComplexGeometry
