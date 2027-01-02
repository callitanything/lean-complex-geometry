module

import ComplexGeometry.LineBundle.Affine.AffineReconstruction
import ComplexGeometry.Surface.Inoue.Period.Slice
public import ComplexGeometry.LineBundle.Affine.AffineReading
public import ComplexGeometry.Surface.Inoue.Group.Marking
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import ComplexGeometry.Fibration.Section.Chart.FiberSolutions

/-!
# Solvability of the affine coordinate equations on Inoue fibers

Use the actual preimage of a fiber in the given covering. Its
simple connectedness identifies the spaces of homogeneous solutions
with those on the Inoue plane.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

open RealUpperAffine

variable {T M B E F G : Type*} [TopologicalSpace T] [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace B] [Group G] [MulAction G T]
  {p : T → M} {π : M → B}

/-- All fibers are Inoue surfaces and the covering restricts to a
universal covering on each fiber. The marking is topological. -/
structure IsInoueFiberCover (p : T → M) {π : M → B}
    (A : ∀ b, EmbeddedAtlas F E (π ⁻¹' {b})) : Prop where
  inoue : ∀ b, letI := (A b).chartedSpace
               IsInoueSurface F (π ⁻¹' {b})
  simplyConnected : ∀ b, SimplyConnectedSpace (p ⁻¹' (π ⁻¹' {b}))

namespace CoverBranches

open LineCocycle LineCocycle.FiberPatch

def RealizesAt (D : CoverBranches p G) (A : ∀ b, EmbeddedAtlas F E (π ⁻¹' {b}))
    (c : B) (ρ : G →* RealUpperAffine) : Prop :=
  letI := (A c).chartedSpace
  ∃ w, D.UpperOn F (π ⁻¹' {c}) ρ w

variable {A : ∀ b, EmbeddedAtlas F E (π ⁻¹' {b})}
  (H : IsInoueFiberCover p A) {D : CoverBranches p G} {ρ : G →* RealUpperAffine}
  [ChartedSpace ℂ B] [FiniteDimensional ℂ F] {b : B} {ι : Type*} {t : ℂ}
  {Q : ι → FiberPatch F π b (D.line E ρ)}

include H in
theorem trivialKernel_of_inoue (hr : HasExpansion ρ) (h : CoversAt Q t) :
    (equations Q).HasTrivialKernel t := by
  intro g hg
  let σ := (rebase 0 0).comp ρ
  have hz : (fun i j x ↦ D.offsets Q σ i j (x,t)) = 0 := by
    funext i j x
    simp [offsets,offset,σ]
  rw [← hz] at hg
  obtain ⟨w,hw⟩ := exists_representative (σ := σ) (fun _ ↦ rfl) hg h
  let c := (chartAt ℂ b).symm t
  let := (A c).chartedSpace
  let := (A c).isManifold
  let := H.simplyConnected c
  have hsec := hw.sectionOn h hg.1 (A c)
  intro i u hu
  rw [← hw.at_lift h hu]
  have hx := h.2.1 i u (interior_subset hu)
  apply zero_of_linear_section (H.inoue c) hr hsec
  change π (p (D.lift (Q i).frame ((Q i).chart.coord.invFun (u,t)))) = c
  rw [D.right _ _ hx.2.2]
  exact (Q i).proj_inv hx

theorem exists_readings_of_realizes (h : CoversAt Q t)
    (hr : D.RealizesAt A ((chartAt ℂ b).symm t) ρ) :
    ∃ u, (equations Q).AffineSectionAt (D.offsets Q ρ) t u ∧
      ∀ i, ∀ y ∈ (Q i).K, 0 ≤ (u i y).im := by
  let c := (chartAt ℂ b).symm t
  let := (A c).chartedSpace
  obtain ⟨f,hs,hi⟩ := hr
  refine ⟨_,affineSectionAt_readings h (A c) hs,fun i y hy ↦ ?_⟩
  have hx := h.2.1 i y hy
  apply le_of_lt (hi _ ?_)
  rw [D.right _ _ hx.2.2]
  exact (Q i).proj_inv hx

include H in
theorem realizes_of_frequently [Finite ι] (hr : HasExpansion ρ) (ht : HasTranslation ρ)
    (h : CoversAt Q t) (hcl : IsClosedMap π)
    (hf : ∃ᶠ s in 𝓝 t, D.RealizesAt A ((chartAt ℂ b).symm s) ρ) :
    D.RealizesAt A ((chartAt ℂ b).symm t) ρ := by
  let U := {z : ℂ | 0 ≤ z.im}
  have hc : IsClosed U := isClosed_le continuous_const Complex.continuous_im
  have hk := trivialKernel_of_inoue H hr h
  obtain ⟨g,hg,hi⟩ := hk.exists_solution_of_frequently h.covers
    (fun i j ↦ (analytic_offsets (Q := Q) ρ i j).continuousOn) hc
    ((hf.and_eventually (h.eventually hcl)).mono fun s hs ↦ exists_readings_of_realizes hs.2 hs.1)
  obtain ⟨w,hw⟩ := exists_representative (σ := ρ) (fun _ ↦ rfl) hg h
  let c := (chartAt ℂ b).symm t
  let := (A c).chartedSpace
  let := (A c).isManifold
  let := H.simplyConnected c
  have hs := hw.sectionOn h hg.1 (A c)
  exact ⟨w,upper_of_nonneg ht hs (fun _ hz ↦ hw.im_nonneg h hi hz)⟩

end CoverBranches

end ComplexGeometry
