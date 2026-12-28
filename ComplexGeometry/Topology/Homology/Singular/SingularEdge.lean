module

public import ComplexGeometry.Topology.Homology.Singular.SingularQuotient
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

/-!
# Path operations on singular edges modulo triangle boundaries
-/

public section

open Set unitInterval

namespace ComplexGeometry.Singular

variable {X : Type*} [TopologicalSpace X] {x y z : X}

@[simp] theorem edge_const (x : X) : edge (ContinuousMap.const I x) = 0 := by
  have h := edge_face (ContinuousMap.const Triangle x)
  have he (i : Fin 3) : face i (ContinuousMap.const Triangle x) = ContinuousMap.const I x := by
    ext t
    rfl
  simp only [he] at h
  exact (add_eq_left.mp h.symm)

theorem edge_trans (p : Path x y) (q : Path y z) :
    edge (p.trans q).toContinuousMap = edge p.toContinuousMap + edge q.toContinuousMap := by
  obtain ⟨tri, h2, h0, h1⟩ := exists_half_square
  let avg : C(I × I, I) := ⟨fun v ↦
    ⟨((v.1 : ℝ) + v.2) / 2, by
      have h₁ := v.1.property.1
      have h₂ := v.1.property.2
      have h₃ := v.2.property.1
      have h₄ := v.2.property.2
      constructor <;> linarith⟩, by
    apply Continuous.subtype_mk
    fun_prop⟩
  let T : C(Triangle, X) := (p.trans q).toContinuousMap.comp (avg.comp tri)
  have hface (i : Fin 3) (t : I) : face i T t = (p.trans q) (avg (face i tri t)) := rfl
  have hfirst : face 2 T = p.toContinuousMap := by
    ext t
    rw [hface, h2]
    simp only [avg, ContinuousMap.coe_mk]
    rw [Path.trans_apply]
    split_ifs with h
    · apply congrArg (fun v : I ↦ p v)
      apply Subtype.ext
      simp
      ring
    · have ht := t.property.2
      exfalso
      norm_num at h
      linarith
  have hsecond : face 0 T = q.toContinuousMap := by
    ext t
    rw [hface, h0]
    simp only [avg, ContinuousMap.coe_mk]
    rw [Path.trans_apply]
    split_ifs with h
    · have ht := t.property.1
      have ht0 : (t : ℝ) = 0 := by
        norm_num at h
        linarith
      have : t = 0 := Subtype.ext ht0
      subst t
      simp
    · apply congrArg (fun v : I ↦ q v)
      apply Subtype.ext
      simp
      ring
  have hdiag : face 1 T = (p.trans q).toContinuousMap := by
    ext t
    rw [hface, h1]
    apply congrArg (fun v : I ↦ (p.trans q) v)
    apply Subtype.ext
    simp [avg]
  simpa only [hfirst, hsecond, hdiag] using (edge_face T)

theorem edge_eq_of_homotopic {p q : Path x y} (h : p.Homotopic q) :
    edge p.toContinuousMap = edge q.toContinuousMap := by
  obtain ⟨H⟩ := h
  obtain ⟨tri, h2, h0, h1⟩ := exists_half_square
  let hmap : C(I × I, X) := H.toHomotopy.toContinuousMap
  let swap : C(I × I, I × I) := ⟨Prod.swap, continuous_swap⟩
  let T₁ : C(Triangle, X) := hmap.comp tri
  let T₂ : C(Triangle, X) := hmap.comp (swap.comp tri)
  have hF₁ (i : Fin 3) (t : I) : face i T₁ t = H (face i tri t) := rfl
  have hF₂ (i : Fin 3) (t : I) : face i T₂ t = H (Prod.swap (face i tri t)) := rfl
  have hfirst : face 2 T₁ = p.toContinuousMap := by
    ext t
    rw [hF₁, h2]
    exact H.apply_zero t
  have hlast : face 0 T₁ = ContinuousMap.const I y := by
    ext t
    rw [hF₁, h0]
    exact H.target t
  have hfirst' : face 2 T₂ = ContinuousMap.const I x := by
    ext t
    rw [hF₂, h2]
    exact H.source t
  have hlast' : face 0 T₂ = q.toContinuousMap := by
    ext t
    rw [hF₂, h0]
    exact H.apply_one t
  have hdiag : face 1 T₁ = face 1 T₂ := by
    ext t
    rw [hF₁, hF₂, h1]
    rfl
  have hleft := edge_face T₁
  have hright := edge_face T₂
  rw [hdiag, hfirst, hlast, edge_const, add_zero] at hleft
  rw [hfirst', hlast', edge_const, zero_add] at hright
  exact hleft.symm.trans hright

@[simp] theorem edge_symm (p : Path x y) :
    edge p.symm.toContinuousMap = -edge p.toContinuousMap := by
  have h := edge_eq_of_homotopic (Path.Homotopic.trans_symm p)
  rw [edge_trans] at h
  have hrefl : (Path.refl x).toContinuousMap = ContinuousMap.const I x := by
    ext t
    rfl
  rw [hrefl, edge_const] at h
  exact eq_neg_of_add_eq_zero_right h

end ComplexGeometry.Singular
