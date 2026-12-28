module

public import ComplexGeometry.Surfaces.InouePlane

/-!
# Faithfulness and conjugation for the triangular action
-/

@[expose] public noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace ComplexGeometry.UpperAffine

open InouePlane

variable (A : UpperAffine)

def toDiffeomorph : InouePlane ≃ₘ⟮𝓘(ℂ, ℂ × ℂ), 𝓘(ℂ, ℂ × ℂ)⟯ InouePlane where
  toEquiv := MulAction.toPerm A
  contMDiff_toFun := holomorphic_smul A
  contMDiff_invFun := holomorphic_smul A⁻¹

theorem ext_smul {g h : UpperAffine} (he : ∀ x : InouePlane, g • x = h • x) : g = h := by
  have ha : g.a = h.a := by
    have hh := congrArg height (he base)
    simpa [height_smul, show height base = 1 by simp [height, base]] using hh
  have hb : g.b = h.b := by
    have hh := congrArg (fun y : InouePlane ↦ y.val.1.re) (he base)
    simpa [val_smul, affine, AffineFibreMap.apply, base] using hh
  have h₂ (w z : ℂ) (hw : 0 < w.im) :
      g.r * z + (g.s * w + g.t) = h.r * z + (h.s * w + h.t) :=
    congrArg (fun y : InouePlane ↦ y.val.2) (he ⟨(w, z), hw⟩)
  have h₀ := h₂ Complex.I 0 (by simp)
  have hr : g.r = h.r := by linear_combination h₂ Complex.I 1 (by simp) - h₀
  have hs : g.s = h.s := by linear_combination h₂ (Complex.I + 1) 0 (by simp) - h₀
  have ht : g.t = h.t := by linear_combination h₀ - Complex.I * hs
  exact UpperAffine.ext ha hb hr hs ht

/-- The linear lift takes source orbits into target orbits exactly when
it conjugates the source group into the target group. -/
def MapsGroup (H K : Subgroup UpperAffine) : Prop :=
  ∀ g ∈ H, A * g * A⁻¹ ∈ K

theorem mapsGroup_iff {H K : Subgroup UpperAffine} :
    A.MapsGroup H K ↔ ∀ g : H, ∃ k : K, ∀ x : InouePlane, A • (g • x) = k • (A • x) := by
  constructor
  · intro h g
    refine ⟨⟨_, h _ g.property⟩, fun x ↦ ?_⟩
    change A • (g.val • x) = (A * g.val * A⁻¹) • (A • x)
    rw [mul_smul, inv_smul_smul, mul_smul]
  intro h g hg
  obtain ⟨k, hk⟩ := h ⟨g, hg⟩
  have he : A * g * A⁻¹ = k.val := by
    apply ext_smul
    intro x
    rw [mul_smul, mul_smul]
    have hh : A • (g • (A⁻¹ • x)) = k.val • (A • (A⁻¹ • x)) := hk _
    rwa [smul_inv_smul] at hh
  rw [he]
  exact k.property

end ComplexGeometry.UpperAffine
