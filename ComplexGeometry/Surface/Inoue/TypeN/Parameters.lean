module

public import ComplexGeometry.Surface.Inoue.Map.Equations
import ComplexGeometry.Surface.Inoue.Family.LocalChoice
import ComplexGeometry.Surface.Inoue.Period.Slice

/-!
# A common horizontal action near an Inoue fiber

The realization locus of each expanding action with translations is
closed. Finiteness up to positive conjugacy gives openness as well.
-/
@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.CoverBranches

open LineCocycle LineCocycle.FiberPatch RealUpperAffine

variable {T M B E F G : Type*} [TopologicalSpace T] [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [Group G] [MulAction G T]
  {p : T → M} {π : M → B} {b : B} {D : CoverBranches p G}
  {ρ : G →* RealUpperAffine}
  {A : ∀ b, EmbeddedAtlas F E (π ⁻¹' {b})} (H : IsInoueFiberCover p A)

theorem UpperOn.congr {S : Set M} [ChartedSpace F S] {w v : T → ℂ}
    (hw : D.UpperOn F S ρ w) (he : ∀ z, p z ∈ S → w z = v z) : D.UpperOn F S ρ v := by
  let := D.sliceAtlas F S
  let := restrictCoverAction D.quotient S
  have h : (fun z : ↥(p ⁻¹' S) ↦ w z.val) = fun z ↦ v z.val := funext fun z ↦ he _ z.property
  refine ⟨?_, fun z hz ↦ he z hz ▸ hw.2 z hz⟩
  change IsSection F ρ (fun z : ↥(p ⁻¹' S) ↦ v z.val)
  rw [← h]
  exact hw.1

theorem RealizesAt.conjugate {σ : G →* RealUpperAffine} (h : D.RealizesAt A b ρ)
    (he : PositivelyConjugate ρ σ) : D.RealizesAt A b σ := by
  let := (A b).chartedSpace
  obtain ⟨u,v,hu,rfl⟩ := he
  obtain ⟨w,hw⟩ := h
  exact ⟨_,hw.rebase hu v⟩

include H in
theorem exists_realizes (D : CoverBranches p G) (b : B) :
    ∃ ρ, IsInoueAction ρ ∧ D.RealizesAt A b ρ := by
  let := (A b).chartedSpace
  let := (A b).isManifold
  let := H.simplyConnected b
  obtain ⟨ρ,w,hρ,hw⟩ := D.exists_inoueAction (H.inoue b)
  exact ⟨ρ,hρ,w,hw⟩

include H in
theorem RealizesAt.unique {σ : G →* RealUpperAffine} (hr : HasTranslation ρ)
    (hs : HasTranslation σ) (h : D.RealizesAt A b ρ) (h' : D.RealizesAt A b σ) :
    PositivelyConjugate ρ σ := by
  let := (A b).chartedSpace
  let := (A b).isManifold
  let := H.simplyConnected b
  obtain ⟨_,hw⟩ := h
  obtain ⟨_,hw'⟩ := h'
  exact conjugate_of_upperOn (H.inoue b) hr hs hw hw'

variable [TopologicalSpace B] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ,E) ∞ M] [IsManifold 𝓘(ℂ) ∞ B]
  (e : E ≃ₗ[ℂ] F × ℂ) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ π) (hpr : IsProperMap π)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) π x))

include H e hp hpr hd

theorem realizes_of_frequently_base (hr : HasExpansion ρ) (ht : HasTranslation ρ)
    (hf : ∃ᶠ c in 𝓝 b, D.RealizesAt A c ρ) : D.RealizesAt A b ρ := by
  obtain ⟨I,Q,hQ⟩ := exists_finite_cover b (D.line E ρ) e hp hpr (fun x _ ↦ hd x)
  have hmem := mem_chart_source ℂ b
  have he := (chartAt ℂ b).left_inv hmem
  rw [← he]
  apply realizes_of_frequently H hr ht hQ hpr.isClosedMap
  intro hn
  apply hf
  filter_upwards [(chartAt ℂ b).open_source.mem_nhds hmem,
    ((chartAt ℂ b).continuousAt hmem).eventually hn] with c hc hc'
  exact fun h ↦ hc' (by rwa [(chartAt ℂ b).left_inv hc])

theorem RealizesAt.eventually (ht : HasTranslation ρ) (h : D.RealizesAt A b ρ) :
    ∀ᶠ c in 𝓝 b, D.RealizesAt A c ρ :=
  eventually_realizes_inoue_action (P := D.RealizesAt A)
    (Eventually.of_forall (D.exists_realizes H))
    (Eventually.of_forall (fun _ _ _ hc h' ↦ h'.conjugate hc))
    (fun _ ↦ realizes_of_frequently_base H e hp hpr hd)
    (fun _ _ ↦ RealizesAt.unique H) ht h

theorem exists_upperOn_near (D : CoverBranches p G) (b : B) :
    ∃ (ρ : G →* RealUpperAffine) (w : T → ℂ), IsInoueAction ρ ∧
      ∀ᶠ c in 𝓝 b, letI := (A c).chartedSpace; D.UpperOn F (π ⁻¹' {c}) ρ w := by
  classical
  obtain ⟨ρ,hr,h⟩ := D.exists_realizes H b
  have hn := h.eventually H e hp hpr hd hr.hasTranslation
  let v (c : B) := if hc : D.RealizesAt A c ρ then Exists.choose hc else 0
  refine ⟨ρ,fun z ↦ v (π (p z)) z,hr,?_⟩
  filter_upwards [hn] with c hc
  let := (A c).chartedSpace
  have hv : D.UpperOn F (π ⁻¹' {c}) ρ (v c) := by
    unfold v
    rw [dite_eq_left hc]
    exact Exists.choose_spec hc
  exact hv.congr fun z hz ↦ by rw [show π (p z) = c from hz]

end ComplexGeometry.CoverBranches
