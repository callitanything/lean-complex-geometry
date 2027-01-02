module

public import ComplexGeometry.Surface.Intersection.Positive.OrthogonalExtension
public import ComplexGeometry.Surface.Intersection.Positive.Proportionality
public import Mathlib.LinearAlgebra.BilinearForm.Properties
import ComplexGeometry.Surface.Intersection.Positive.Orientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Restricting matched pairings along two orthogonal vectors
-/

@[expose] public noncomputable section
namespace ComplexGeometry.SurfaceAnalysis
open Module

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {I : Type} [Fintype I] [DecidableEq I]
   {q : LinearMap.BilinForm ℝ W} {s : ℝ} {u v : I → W}
   {G : Type*} [AddCommGroup G] [Module ℤ G] {b : LinearMap.BilinForm ℤ G}
   {H : Type*} [AddCommGroup H] [Module ℤ H] (d : LinearMap.BilinForm ℤ H)
   (m : Matched b q)
   {e f : G} {A B : W}
set_option maxHeartbeats 985000

theorem Matched.drop_two
    (he : m.holds e A) (hf : m.holds f B)
    (hee : b e e = -1) (hff : b f f = -1)
    (hef : b e f = 0) (hfe : b f e = 0)
    (ha : q A A < 0)
    (symm : b.IsSymm)
    (w : I → H) (x y : I → G)
    (hx : ∀ i, m.holds (x i) (u i)) (hy : ∀ i, m.holds (y i) (v i))
    (hxe : ∀ i, b (x i) e = 0) (hye : ∀ i, b (y i) e = 0)
    (hxf : ∀ i, b (x i) f = 0) (hyf : ∀ i, b (y i) f = 0)
    (hp : ∀ i j, b (x i) (x j) = d (w i) (w j))
    (hxy : ∀ i j, b (x i) (y j) = if i = j then 1 else 0)
    (hn : ∀ z, d z z ≤ 0) :
    DualRow q (-q A A) (extendRow (extendRow u A) B) (extendRow (extendRow v (-A)) (-B)) ∧
      Nonpositive q (extendRow (extendRow u A) B) := by
  have h0 : q B B = q A A := by
    have hr := m.proportional he hee hf hf hfe hef
    simpa [hff] using hr
  have h1 : q B A = 0 := m.vanish hf he hfe
  have h2 : q A B = 0 := m.vanish he hf hef
  have hx' (i) : b e (x i) = 0 := (symm.eq _ _).trans (hxe i)
  have hy' (i) : b e (y i) = 0 := (symm.eq _ _).trans (hye i)
  have h0' : q B B < 0 := h0 ▸ ha
  have hl (i) : q A (v i) = 0 := m.vanish he (hy i) (hy' i)
  have hr (i) : q (u i) A = 0 := m.vanish (hx i) he (hxe i)
  have hr' (i) : q (extendRow u A i) B = 0 := by
    cases i with
    | none => exact h2
    | some i => exact m.vanish (hx i) hf (hxf i)
  constructor
  · have hrw : DualRow q (-q A A) u v := by
      intro i j
      rw [m.proportional he hee (hx i) (hy j) (hxe i) (hy' j),hxy]
      split <;> simp
    refine (hrw.extend (neg_neg _).symm hl hr).extend (by rw [h0,neg_neg]) ?_ hr'
    rintro (_|i)
    · simp [extendRow,h1]
    · exact m.vanish hf (hy i) ((symm.eq _ _).trans (hyf i))
  · have hn' : Nonpositive q u := by
      intro c
      apply le_of_not_gt
      intro hc
      have test : ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ q (s • A + t • B) (s • A + t • B) ≤ 0 :=
        ⟨1,0,.inl one_ne_zero,by simpa using ha.le⟩
      obtain ⟨z,hz⟩ := m.positive_integral_self d he hf hee hff hef hfe test w x u c hx hxe hx' hp hc
      exact (hn z).not_gt hz
    refine (hn'.extend ha.le (fun i ↦ m.vanish he (hx i) (hx' i)) hr).extend h0'.le ?_ hr'
    rintro (_|i)
    · exact h1
    · exact m.vanish hf (hx i) ((symm.eq _ _).trans (hxf i))

end ComplexGeometry.SurfaceAnalysis
