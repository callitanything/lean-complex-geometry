module

public import ComplexGeometry.Topology.FiberBundle.Transport.FiberPathLift
import ComplexGeometry.Topology.FiberBundle.Transport.ProductTransport
public import Mathlib.Topology.Order.ProjIcc
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberProductChart

/-!
# Transport of compactly parametrized paths in a locally trivial map
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} {a b c : B} {γ : Path a b}

namespace HasLocalProducts

/-- Lift a path in the base, simultaneously for all points in its initial fiber. -/
theorem nonempty_fiberPathLift (h : HasLocalProducts p) (γ : Path a b) :
    Nonempty (FiberPathLift p γ) := by
  classical
  choose V hVo hVc hVt using h
  let F := ↥(p ⁻¹' {a})
  let R : B → (F → X) → Prop := fun c e ↦ BijOn e univ (p ⁻¹' {c})
  let transports (c : B) : FiberTransport R (V c) :=
    ((Classical.choice (hVt c)).nonempty_transport (hVo c) F).some
  let clamp : ℝ → I := Set.projIcc 0 1 (by norm_num)
  let H : ℝ → I → B := fun s t ↦ γ (clamp s * t)
  have hH : Continuous (uncurry H) := by
    dsimp [H, clamp]
    fun_prop
  have hH0 (t : I) : H 0 t = a := by simp [H, clamp]
  have hH1 (t : I) : H 1 t = γ t := by simp [H, clamp]
  have hA : ∀ t ∈ ({0} : Set I), ∀ s, H s t = H 0 t := by
    intro t ht s
    have ht' : t = 0 := ht
    subst t
    simp [H]
  let init : I → F → X := fun _ x ↦ x.val
  have hinit : Continuous (uncurry init) := continuous_subtypeVal.comp continuous_snd
  have hinitR : ∀ t, R (H 0 t) (init t) := by
    intro t
    rw [hH0]
    refine ⟨?_, ?_, ?_⟩
    · intro x _; exact x.property
    · intro x _ y _ hxy; exact Subtype.ext hxy
    · intro x hx; exact ⟨⟨x, hx⟩, trivial, rfl⟩
  obtain ⟨e, he, hr, heq⟩ := exists_transport_along_homotopy
    (K := (univ : Set I)) (A := {0}) isCompact_univ hVo
    (fun c ↦ ⟨c, hVc c⟩) transports hH (by simp) hA hinit hinitR
  refine ⟨⟨⟨uncurry e, he⟩, ?_, ?_⟩⟩
  · intro x
    exact congrFun (heq (by simp : (0 : I) ∈ ({0} : Set I))) x
  · intro t
    change BijOn (e t) univ (p ⁻¹' {γ t})
    simpa only [hH1] using hr t

/-- A deformation relative to both endpoints transports a whole lift while
keeping its endpoint map fixed. -/
theorem exists_fiberPathLift_of_homotopic (h : HasLocalProducts p)
    {δ : Path a b} (hγ : γ.Homotopic δ) (T : FiberPathLift p γ) :
    ∃ S : FiberPathLift p δ, S.last = T.last := by
  classical
  obtain ⟨H₀⟩ := hγ
  choose V hVo hVc hVt using h
  let F := ↥(p ⁻¹' {a})
  let R : B → (F → X) → Prop := fun c e ↦ BijOn e univ (p ⁻¹' {c})
  let transports (c : B) : FiberTransport R (V c) :=
    ((Classical.choice (hVt c)).nonempty_transport (hVo c) F).some
  let clamp : ℝ → I := Set.projIcc 0 1 (by norm_num)
  let H : ℝ → I → B := fun s t ↦ H₀ (clamp s, t)
  have hH : Continuous (uncurry H) := by
    apply H₀.toHomotopy.continuous.comp
    dsimp [H, clamp]
    fun_prop
  have hH0 (t : I) : H 0 t = γ t := by simp [H, clamp]
  have hH1 (t : I) : H 1 t = δ t := by simp [H, clamp]
  have hA : ∀ t ∈ ({0, 1} : Set I), ∀ s, H s t = H 0 t := by
    intro t ht s
    rcases ht with ht | ht
    · subst t; simp [H]
    · have ht' : t = 1 := ht
      subst t; simp [H]
  let init : I → F → X := fun t x ↦ T.lift (t,x)
  have hinit : Continuous (uncurry init) := T.lift.continuous
  have hinitR : ∀ t, R (H 0 t) (init t) := by
    intro t
    rw [hH0]
    exact T.bij t
  obtain ⟨e, he, hr, heq⟩ := exists_transport_along_homotopy
    (K := (univ : Set I)) (A := {0, 1}) isCompact_univ hVo
    (fun c ↦ ⟨c, hVc c⟩) transports hH (by simp) hA hinit hinitR
  let S : FiberPathLift p δ := ⟨⟨uncurry e, he⟩, by
    intro x
    exact (congrFun (heq (by simp : (0 : I) ∈ ({0, 1} : Set I))) x).trans (T.start x),
    by
      intro t
      change BijOn (e t) univ (p ⁻¹' {δ t})
      simpa only [hH1] using hr t⟩
  refine ⟨S, ?_⟩
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact congrFun (heq (by simp : (1 : I) ∈ ({0, 1} : Set I))) x

end HasLocalProducts

end ComplexGeometry
