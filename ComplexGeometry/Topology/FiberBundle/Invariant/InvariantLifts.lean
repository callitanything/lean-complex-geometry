module

public import ComplexGeometry.Topology.FiberBundle.Transport.FiberMonodromy
import ComplexGeometry.Topology.FiberBundle.Transport.LiftComparison
import ComplexGeometry.Topology.Homotopy.HomotopicMaps

/-!
# Invariant functionals on two families of lifts
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open unitInterval

variable {X B K : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace K]
  {p : C(X, B)} {a b : B} [T2Space X] [CompactSpace ↥(p ⁻¹' {a})]
  {n : ℕ} {f : Module.Dual ℚ (RationalHomology ↥(p ⁻¹' {a}) n)}

namespace HasLocalProducts

variable (h : HasLocalProducts p)

/-- Restriction of a global functional is invariant under monodromy. -/
theorem restriction_mem_invariantPeriods (L : Module.Dual ℚ (RationalHomology X n)) :
    L.comp (RationalHomology.map (ContinuousMap.subtypeVal (p ⁻¹' {a})) n) ∈
      h.invariantPeriods a n := by
  apply (h.mem_invariantPeriods_iff_paths).mpr
  intro γ
  let T := (h.nonempty_fiberPathLift γ).some
  rw [h.pathAction_eq T n]
  ext z
  change L (RationalHomology.map (ContinuousMap.subtypeVal (p ⁻¹' {a})) n
      (RationalHomology.map T.last n z)) = _
  rw [RationalHomology.map_comp_apply]
  have hh := RationalHomology.map_eq_of_homotopic T.homotopic_inclusion n
  exact congrArg (fun m ↦ L (m z)) hh.symm

/-- Compare two families of lifts with the same endpoint. They may project to
different paths, each independent of the parameter in the test space. -/
theorem invariant_on_lifts (hf : f ∈ h.invariantPeriods a n)
    (γ δ : Path a b) (u v : C(K, ↥(p ⁻¹' {a}))) (H G : C(I × K, X))
    (hp : ∀ t x, p (H (t, x)) = γ t) (hq : ∀ t x, p (G (t, x)) = δ t)
    (hs : ∀ x, H (0, x) = (u x).val) (ht : ∀ x, G (0, x) = (v x).val)
    (he : ∀ x, H (1, x) = G (1, x)) :
    f.comp (RationalHomology.map u n) = f.comp (RationalHomology.map v n) := by
  let T := (h.nonempty_fiberPathLift γ).some
  let S := (h.nonempty_fiberPathLift δ).some
  let y : C(K, ↥(p ⁻¹' {b})) := ⟨fun x ↦ ⟨H (1, x), by
    change p (H (1, x)) = b
    exact (hp 1 x).trans γ.target⟩,
    (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk
      (fun x ↦ (hp 1 x).trans γ.target)⟩
  have hT : (h.pathAction γ n).comp (RationalHomology.map u n) =
      RationalHomology.map y n := by
    rw [h.pathAction_eq T n, RationalHomology.map_comp]
    apply RationalHomology.map_eq_of_homotopic
    apply T.homotopic_last u y H hp hs
    intro x
    rfl
  have hS : (h.pathAction δ n).comp (RationalHomology.map v n) =
      RationalHomology.map y n := by
    rw [h.pathAction_eq S n, RationalHomology.map_comp]
    apply RationalHomology.map_eq_of_homotopic
    apply S.homotopic_last v y G hq ht
    intro x
    exact (he x).symm
  have hloopγ := (h.mem_invariantPeriods_iff_paths.mp hf) (γ.trans δ.symm)
  have hloopδ := (h.mem_invariantPeriods_iff_paths.mp hf) (δ.trans δ.symm)
  rw [h.pathAction_trans] at hloopγ hloopδ
  ext z
  have h1 := DFunLike.congr_fun hloopγ (RationalHomology.map u n z)
  have h2 := DFunLike.congr_fun hloopδ (RationalHomology.map v n z)
  have h3 := DFunLike.congr_fun (hT.trans hS.symm) z
  simp only [LinearMap.comp_apply] at h1 h2 h3 ⊢
  calc
    f (RationalHomology.map u n z) =
        f (h.pathAction δ.symm n (h.pathAction γ n (RationalHomology.map u n z))) := h1.symm
    _ = f (h.pathAction δ.symm n (h.pathAction δ n (RationalHomology.map v n z))) := by rw [h3]
    _ = f (RationalHomology.map v n z) := h2

end HasLocalProducts

end ComplexGeometry
