module

public import ComplexGeometry.LineBundle.Affine.AffineReading
import ComplexGeometry.Fibration.Section.Chart.FiberReading

/-!
# Reconstructing an affine section from chart solutions

Allow an action with the same slopes and different displacements.
Taking zero displacements will also treat the homogeneous equations.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.CoverBranches

open LineCocycle LineCocycle.FiberPatch RealUpperAffine

variable {T M B E F G ι : Type*} [TopologicalSpace T] [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace B] [ChartedSpace ℂ B] [Group G] [MulAction G T]
  {p : T → M} {π : M → B} {b : B} {t : ℂ} {D : CoverBranches p G}
  {ρ : G →* RealUpperAffine} {Q : ι → LineCocycle.FiberPatch F π b (D.line E ρ)}

def Represents (D : CoverBranches p G) (Q : ι → FiberPatch F π b (D.line E ρ))
    (σ : G →* RealUpperAffine) (t : ℂ) (g : ι → F → ℂ) (w : T → ℂ) : Prop :=
  ∀ z, π (p z) = (chartAt ℂ b).symm t → ∀ i, p z ∈ (Q i).domain →
    w z = (σ (D.coord (Q i).frame z)).act (g i ((Q i).chart.coord (p z)).1)

variable {σ : G →* RealUpperAffine} {g : ι → F → ℂ}
  (ha : ∀ a, (σ a).a = (ρ a).a)
  (hg : (equations Q).Solves t (fun i j x ↦ D.offsets Q σ i j (x,t)) g)

include ha hg in
theorem affine_change_of_solves (ht : t ∈ (chartAt ℂ b).target)
    {x : M} (he : π x = (chartAt ℂ b).symm t)
    {i j : ι} (hi : x ∈ (Q i).domain) (hj : x ∈ (Q j).domain) :
    g i ((Q i).chart.coord x).1 =
      (σ (D.change (Q j).frame (Q i).frame x)).act (g j ((Q j).chart.coord x).1) := by
  have hz := (Q i).coord_eq_of_proj hi.1 ht he
  have ho : (((Q i).chart.coord x).1,t) ∈ (Q i).overlap (Q j) := by
    rw [← hz]
    exact (Q i).mem_overlap _ hi.1 hj
  let z := (Q i).chart.coord.invFun (((Q i).chart.coord x).1,t)
  have he' : z = x := by unfold z; rw [← hz,(Q i).inv_coord hi.1]
  have hv := hg.2 i j _ hi.2 ho
  change g i ((Q i).chart.coord x).1 -
    (↑(ρ (D.change (Q j).frame (Q i).frame z)).a : ℂ) *
      g j ((Q j).chart.coord z).1 = (σ (D.change (Q j).frame (Q i).frame z)).b at hv
  rw [he',← ha,sub_eq_iff_eq_add'] at hv
  exact hv

include ha hg in
theorem exists_representative (h : CoversAt Q t) : ∃ w, D.Represents Q σ t g w := by
  let u (z : T) (i : ι) :=
    (σ (D.coord (Q i).frame z)).act (g i ((Q i).chart.coord (p z)).1)
  have hu (z : T) : ∃ c : ℂ, π (p z) = (chartAt ℂ b).symm t →
      ∀ i, p z ∈ (Q i).domain → c = u z i := by
    by_cases hz : π (p z) = (chartAt ℂ b).symm t
    · obtain ⟨i,hi⟩ := h.2.2 _ hz
      refine ⟨u z i,fun _ j hj ↦ ?_⟩
      unfold u
      rw [affine_change_of_solves ha hg h.1 hz hi hj,← act_mul,← map_mul,
        ← D.coord_change hj.1.2 hi.1.2]
    exact ⟨0,fun he ↦ (hz he).elim⟩
  choose w hw using hu
  exact ⟨w,hw⟩

variable {w : T → ℂ}

omit [FiniteDimensional ℂ F] in
theorem Represents.sectionOn (hw : D.Represents Q σ t g w) (h : CoversAt Q t)
    (hreg : ∀ i, AnalyticOnNhd ℂ (g i) (interior (Q i).K))
    (A : EmbeddedAtlas F E (π ⁻¹' {(chartAt ℂ b).symm t})) :
    letI := A.chartedSpace
    D.SectionOn F (π ⁻¹' {(chartAt ℂ b).symm t}) σ w := by
  let S := π ⁻¹' {(chartAt ℂ b).symm t}
  let := A.chartedSpace
  let := A.isManifold
  let := D.sliceAtlas F S
  let := restrictCoverAction D.quotient S
  have hv : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ (fun z : ↥(p ⁻¹' S) ↦ p z.val) :=
    A.contMDiff_val.comp (D.sliceLocalDiffeomorph F S).contMDiff
  refine ⟨fun z ↦ ?_,fun a z ↦ ?_⟩
  · obtain ⟨i,hi⟩ := h.2.2 (p z.val) z.property
    have hs := ((Q i).contMDiffAt_vertical hi.1).comp z hv.contMDiffAt
    have hh := (contMDiffAt_iff_contDiffAt.mpr (hreg i _ hi.2).contDiffAt).comp z hs
    let r := σ (D.coord (Q i).frame z.val)
    apply (r.contMDiff_act.contMDiffAt.comp z hh).congr_of_eventuallyEq
    filter_upwards [hv.continuous.continuousAt.preimage_mem_nhds ((Q i).open_domain.mem_nhds hi),
      continuous_subtypeVal.continuousAt.eventually (D.eventually_coord hi.1.2)] with y hy he
    have hy' := hw y.val y.property i hy
    rw [he] at hy'
    exact hy'
  · obtain ⟨i,hi⟩ := h.2.2 (p z.val) z.property
    change w (a • z.val) = (σ a).act (w z.val)
    have he := D.quotient.map_smul a (e := z.val)
    rw [hw _ (by rw [he]; exact z.property) i (by rwa [he]), hw _ z.property i hi,
      D.coord_action hi.1.2,he,map_mul,act_mul]

omit [FiniteDimensional ℂ F] in
theorem Represents.at_lift (hw : D.Represents Q σ t g w) (h : CoversAt Q t)
    {i : ι} {u : F} (hu : u ∈ interior (Q i).K) :
    D.readings Q w t i u = g i u := by
  let x := (Q i).chart.coord.invFun (u,t)
  have hx := h.2.1 i u (interior_subset hu)
  have hi : x ∈ (Q i).domain := (Q i).inv_mem_domain hx hu
  have he : p (D.lift (Q i).frame x) = x := D.right _ _ hi.1.2
  have hs := hw (D.lift (Q i).frame x) (by rw [he]; exact (Q i).proj_inv hx)
    i (by rwa [he])
  have hr : D.coord (Q i).frame (D.lift (Q i).frame x) = 1 :=
    D.change_self hi.1.2
  have hc : (Q i).chart.coord x = (u,t) := (Q i).coord_inv hx
  rw [hr,map_one,act_one,he,hc] at hs
  exact hs

omit [FiniteDimensional ℂ F] in
theorem Represents.im_nonneg (hw : D.Represents Q σ t g w) (h : CoversAt Q t)
    (hi : ∀ i, ∀ u ∈ interior (Q i).K, 0 ≤ (g i u).im)
    {z : T} (hz : π (p z) = (chartAt ℂ b).symm t) : 0 ≤ (w z).im := by
  obtain ⟨i,hz'⟩ := h.2.2 _ hz
  rw [hw z hz i hz', act_im]
  exact mul_nonneg (σ _).pos.le (hi i _ hz'.2)

end ComplexGeometry.CoverBranches
