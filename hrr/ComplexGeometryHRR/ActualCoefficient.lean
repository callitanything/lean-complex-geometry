module

public import ANNS.ChapterIII.BundlePresentation
public import AtiyahSinger.Topology.ModelBundleTopology
public import AtiyahSinger.Topology.BundleKZero

@[expose] public section

/-! Use the given holomorphic bundle as an actual topological coefficient.
No choice of norm on its fibers is required for the K class. -/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Bundle

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H r) V)] (P : HolBundle.Presentation A V r)

include P in
theorem coefficient_rank (x : X) : Module.finrank ℂ (V x) = r := by
  obtain ⟨i, hi⟩ := P.cover x
  exact (P.frameEquiv i x hi).finrank_eq.trans (by simp [H])

include P in
theorem coefficient_finite :
    letI := modelTopology (H r) V
    IsFiniteRank V := by
  let := modelTopology (H r) V
  constructor
  intro x
  obtain ⟨i, hi⟩ := P.cover x
  let e := P.e i
  let := P.linear i
  let e₀ : TotalSpace Unit V ≃ₜ TotalSpace (H r) V :=
    { toEquiv := unitTotalEquiv (H r) V
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr continuous_id }
  let c : Trivialization (Fin r → ℂ) (π Unit V) :=
    e.compHomeomorph e₀
  refine ⟨r, c, hi, ?_⟩
  intro y hy
  exact e.toPretrivialization.linear ℂ hy

variable [T2Space X] [CompactSpace X]

def coefficient_class : ComplexKZero X := by
  letI := modelTopology (H r) V
  letI := coefficient_finite P
  exact ComplexBundle.kZeroClass V

/-- Changing the system of frames on the same topological family
does not change its K class. -/
theorem coefficient_class_frames (Q : HolBundle.Presentation A V r) :
    coefficient_class P = coefficient_class Q := rfl

end IndexInterop
