module

public import ComplexGeometry.Divisor.LineBundle.DivisorFrames

/-!
# Restriction of a divisor line along a map into its support
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer holomorphicGerms
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {U V : Opens M} {x : M}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]

open scoped moduleStalk

namespace LineCocycle

variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ} {s : L.sections}

namespace DivisorFrames

variable (F : DivisorFrames s A)
  {D Y : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace Y] [ChartedSpace D Y] {p : Y → M}
  (hp : ContMDiff 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ p) (hz : ∀ y, s.val (p y) = 0)

include hp in
theorem regular_eval {i : M} {y : Y} (hi : p y ∈ F.domain i)
    {v : ∀ x, moduleStalk A x} (hv : IsStalkSectionAt v (p y)) :
    ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ) ∞ (fun z ↦ (F.generator i (p z)).eval (hz z) (v (p z))) y := by
  obtain ⟨f,hf⟩ := hv.exists_smul hi ((F.generator i (p y)).generates _)
  obtain ⟨ha,_⟩ := hf.self_of_nhds
  apply (ha.comp y (hp y)).congr_of_eventuallyEq
  filter_upwards [(hp y).continuousAt.eventually hf] with z h
  obtain ⟨h,h'⟩ := h
  rw [h',IsDivisorGenerator.eval_smul_self]
  rfl

/-- The actual holomorphic line on the source of a holomorphic map. -/
def pullback : LineCocycle D Y M where
  domain i := Opens.comap ⟨p,hp.continuous⟩ (F.domain i)
  indexAt := p
  mem_domain y := F.mem_domain (p y)
  factor i j y := (F.generator j (p y)).eval (hz y) (F.frame i (p y))
  regular i j _ hy :=
    (F.regular_eval hp hz (i := j) (v := F.frame i) hy.2 hy.1).contMDiffWithinAt
  self i y _ := (F.generator i (p y)).eval_self (hz y)
  comp _ j k y _ _ _ :=
    (F.generator k (p y)).eval_change (F.generator j (p y)) (hz y) _

theorem pullback_coeff (i : M) (v : ∀ x, moduleStalk A x) (y : Y) :
    (F.pullback hp hz).coeff (fun z ↦ F.eval (hz z) (v (p z))) i y =
      (F.generator i (p y)).eval (hz y) (v (p y)) :=
  ((F.generator i (p y)).eval_change (F.generator (p y) (p y)) (hz y) _).symm

theorem mem_sections_pullback {v : ∀ x, moduleStalk A x}
    (hv : ∀ y, IsStalkSectionAt v (p y)) :
    (fun z ↦ F.eval (hz z) (v (p z))) ∈ (F.pullback hp hz).sections := by
  apply (F.pullback hp hz).mem_sections_iff_at_index.mpr
  intro y
  erw [show (F.pullback hp hz).coeff (fun z ↦ F.eval (hz z) (v (p z))) (p y) = _
    from funext (F.pullback_coeff hp hz (p y) v)]
  exact F.regular_eval hp hz (F.mem_domain _) (hv y)

/-- Restriction on global sections, including nonreduced divisors. -/
def pullbackSections : moduleCohomology A 0 →ₗ[ℂ] (F.pullback hp hz).sections where
  toFun u := ⟨_,F.mem_sections_pullback hp hz (v := fun y ↦ cohomologyZeroGerm A y u)
    (fun y ↦ isStalkSectionAt_cohomologyZeroGerm u (p y))⟩
  map_add' u v := by
    apply Subtype.ext
    funext y
    exact ((F.eval (hz y)).comp (cohomologyZeroGerm A (p y))).map_add u v
  map_smul' c v := by
    apply Subtype.ext
    funext y
    exact ((F.eval (hz y)).comp (cohomologyZeroGerm A (p y))).map_smul c v

theorem pullbackSections_apply (u : moduleCohomology A 0) (y : Y) :
    (F.pullbackSections hp hz u).val y = F.eval (hz y) (cohomologyZeroGerm A (p y) u) := rfl

theorem pullbackSections_ne_zero_iff (u : moduleCohomology A 0) (y : Y) :
    (F.pullbackSections hp hz u).val y ≠ 0 ↔
      IsDivisorGenerator s (cohomologyZeroGerm A (p y) u) :=
  (F.generator (p y) (p y)).eval_ne_zero_iff (hz y) _

variable {H Z : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [TopologicalSpace Z] [ChartedSpace H Z] {g : Z → Y}
  (hg : ContMDiff 𝓘(ℂ,H) 𝓘(ℂ,D) ∞ g)

theorem pullback_comp : (F.pullback hp hz).pullback hg =
    F.pullback (hp.comp hg) (fun z ↦ hz (g z)) := rfl

theorem pullbackSections_comp (u : moduleCohomology A 0) :
    (F.pullback hp hz).pullbackSections hg (F.pullbackSections hp hz u) =
      F.pullbackSections (hp.comp hg) (fun z ↦ hz (g z)) u := rfl

end DivisorFrames

end LineCocycle

end ComplexGeometry
