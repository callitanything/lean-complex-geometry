module

public import ComplexGeometry.Topology.FibreBundle.Transport.FibrePathLift
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Compactness.Compact

/-!
# Independence of the endpoint action on homology
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open unitInterval

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B]
  {p : C(X, B)} {a b c : B} {γ : Path a b}

namespace FibrePathLift

variable [T2Space X] [CompactSpace ↥(p ⁻¹' {a})]

/-- Coordinates on the pullback along the path. -/
theorem exists_path_coordinates (T : FibrePathLift p γ) :
    ∃ k : C(↥{z : I × X | p z.2 = γ z.1}, ↥(p ⁻¹' {a})),
      ∀ t x, k ⟨(t, T.lift (t, x)), T.over t x⟩ = x := by
  let P := ↥{z : I × X | p z.2 = γ z.1}
  let f : I × ↥(p ⁻¹' {a}) → P := fun q ↦ ⟨(q.1, T.lift q), T.over q.1 q.2⟩
  have hf : Continuous f := (continuous_fst.prodMk T.lift.continuous).subtype_mk _
  have hi : Injective f := by
    rintro ⟨t,x⟩ ⟨s,y⟩ he
    have ht : t = s := congrArg (fun z : P ↦ z.val.1) he
    subst s
    have hx : T.lift (t,x) = T.lift (t,y) := congrArg (fun z : P ↦ z.val.2) he
    have hxy := (T.bij t).2.1 (mem_univ x) (mem_univ y) hx
    exact congrArg (fun w ↦ (t,w)) hxy
  have hs : Surjective f := by
    rintro ⟨⟨t,y⟩, hy⟩
    obtain ⟨x, hx, he⟩ := (T.bij t).2.2 (show y ∈ p ⁻¹' {γ t} from hy)
    exact ⟨(t,x), Subtype.ext (Prod.ext rfl he)⟩
  let e : I × ↥(p ⁻¹' {a}) ≃ₜ P :=
    ((isHomeomorph_iff_continuous_bijective).mpr ⟨hf, hi, hs⟩).homeomorph f
  refine ⟨⟨fun z ↦ (e.symm z).2, continuous_snd.comp e.symm.continuous⟩, ?_⟩
  intro t x
  change (e.symm (e (t,x))).2 = x
  rw [e.symm_apply_apply]

/-- Transport along the path gives the endpoint of any continuous family of
lifts up to homotopy within the terminal fibre. -/
theorem homotopic_last (T : FibrePathLift p γ) {K : Type} [TopologicalSpace K]
    (f : C(K, ↥(p ⁻¹' {a}))) (g : C(K, ↥(p ⁻¹' {b})))
    (H : C(I × K, X)) (hp : ∀ t x, p (H (t, x)) = γ t)
    (hs : ∀ x, H (0, x) = (f x).val) (ht : ∀ x, H (1, x) = (g x).val) :
    (T.last.comp f).Homotopic g := by
  obtain ⟨k, hk⟩ := T.exists_path_coordinates
  let K' : C(I × K, ↥(p ⁻¹' {a})) :=
    ⟨fun q ↦ k ⟨(q.1, H q), hp q.1 q.2⟩,
      k.continuous.comp ((continuous_fst.prodMk H.continuous).subtype_mk _)⟩
  have hstart (x : K) : K' (0,x) = f x := by
    change k ⟨(0, H (0,x)), hp 0 x⟩ = f x
    have he : (⟨(0, H (0,x)), hp 0 x⟩ : ↥{z : I × X | p z.2 = γ z.1}) =
        ⟨(0, T.lift (0, f x)), T.over 0 (f x)⟩ := by
      apply Subtype.ext
      simp only [hs, T.start]
    rw [he, hk]
  have hend (x : K) : T.last (K' (1,x)) = g x := by
    obtain ⟨w, hw, he⟩ := (T.bij 1).2.2 (show H (1,x) ∈ p ⁻¹' {γ 1} from hp 1 x)
    have heq : (⟨(1,H (1,x)), hp 1 x⟩ : ↥{z : I × X | p z.2 = γ z.1}) =
        ⟨(1,T.lift (1,w)), T.over 1 w⟩ := by
      apply Subtype.ext
      exact Prod.ext rfl he.symm
    have hk1 : K' (1,x) = w := by
      change k ⟨(1,H (1,x)), hp 1 x⟩ = w
      rw [heq, hk]
    apply Subtype.ext
    change T.lift (1, K' (1,x)) = (g x).val
    rw [hk1]
    exact he.trans (ht x)
  let J : C(I × K, ↥(p ⁻¹' {b})) := T.last.comp K'
  exact ⟨⟨J, fun x ↦ by simp [J, hstart], fun x ↦ by simpa [J] using hend x⟩⟩

theorem last_homotopic (S T : FibrePathLift p γ) :
    S.last.Homotopic T.last := by
  apply ContinuousMap.Homotopic.symm
  change (T.last.comp (ContinuousMap.id _)).Homotopic S.last
  apply T.homotopic_last (ContinuousMap.id _) S.last S.lift
  · exact S.over
  · exact S.start
  · intro x
    rfl

end FibrePathLift

end ComplexGeometry
