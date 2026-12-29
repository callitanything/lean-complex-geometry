module

public import ComplexGeometry.Topology.FibreBundle.Transport.FibreMotion
public import ComplexGeometry.Topology.FibreBundle.Restriction.TubeInvariants
public import ComplexGeometry.Topology.FibreBundle.Transport.LiftComparison
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Fibrewise invariants from identifications on the covering plane
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

open TopologicalSpace unitInterval RationalCohomology

variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
  [T2Space X] {p : C(X,B)} {u : ℂ → B} (T : FibreMotion p u F)

include T in
/-- Test all loop transports by lifting them to paths in the plane. -/
theorem FibreMotion.mem_invariant_of_returns (hu : IsCoveringMap u)
    [CompactSpace ↥(p ⁻¹' {u 0})]
    (hr : ∀ z (h : u z = u 0), pullback (T.atReturn z h) 1 = pullback (T.atReturn 0 rfl) 1)
    (α : RationalCohomology ↥(p ⁻¹' {u 0}) 1) :
    α ∈ invariantFibreClasses p (⟨u 0,trivial⟩ : ↥(⊤ : Opens B)) 1 := by
  rw [mem_invariantFibreClasses_iff]
  intro γ S
  let δ : Path (u 0) (u 0) := γ.map continuous_subtypeVal
  obtain ⟨l,hl,h₀⟩ := hu.exists_path_lifts ⟨δ,δ.continuous⟩ 0 δ.source
  have hx (t : I) : u (l t) = δ t := congrFun hl t
  have ht : u (l 1) = u 0 := (hx 1).trans δ.target
  let H : C(I × F,X) := ⟨fun x ↦ T.toContinuousMap (l x.1,x.2),
    T.toContinuousMap.continuous.comp ((l.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  have hh := S.homotopic_last (T.atReturn 0 rfl) (T.atReturn (l 1) ht) H
    (fun t x ↦ (T.projects (l t) x).trans (hx t))
    (fun x ↦ by change T.toContinuousMap (l 0, x) = T.toContinuousMap (0, x); rw [h₀])
    (fun _ ↦ rfl)
  let e : F ≃ₜ ↥(p ⁻¹' {u 0}) := (T.iso 0).homeomorph _
  apply injective_homeomorph_pullback e 1
  change pullback (T.atReturn 0 rfl) 1 (pullback S.last 1 α) =
    pullback (T.atReturn 0 rfl) 1 α
  rw [pullback_comp_apply,pullback_eq_of_homotopic hh,hr]

end ComplexGeometry
