module

public import ComplexGeometry.Sheaf.Module.Frame.FrameCoefficient

/-!
# Values of sections in fixed module frames

A coefficient on an overlap can be read on any smaller common open
through the point. The value outside the overlap is immaterial.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Function TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {U V W Z : Opens X} {s : onOpen N U} (hs : IsFrame N s)
  (v : onOpen N V) {x : X}

open scoped Classical in
def IsFrame.value {s : onOpen N U} (hs : IsFrame N s) (v : onOpen N V) (x : X) : ℂ :=
  if h : x ∈ V ⊓ U then
    hs.coeff inf_le_right (HolomorphicModule.restrict N (inf_le_left : V ⊓ U ≤ V) v) ⟨x, h⟩
  else 0

theorem IsFrame.value_eq (j : W ≤ V) (i : W ≤ U) (hx : x ∈ W) :
    hs.value v x = hs.coeff i (HolomorphicModule.restrict N j v) ⟨x, hx⟩ := by
  have hi : W ≤ V ⊓ U := le_inf j i
  have h := hs.coeff_restrict (inf_le_right : V ⊓ U ≤ U) hi
    (HolomorphicModule.restrict N inf_le_left v)
  rw [restrict_restrict] at h
  rw [IsFrame.value, dite_eq_left (hi hx)]
  exact (congrArg (fun g : HolomorphicFunction E W ↦ g ⟨x, hx⟩) h).symm

theorem IsFrame.contMDiffOn_value :
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ) ∞ (hs.value v) (↑V ∩ ↑U) := by
  let W := V ⊓ U
  have he : hs.value v ∘ (Subtype.val : W → X) =
      ⇑(hs.coeff (inf_le_right : W ≤ U) (HolomorphicModule.restrict N inf_le_left v)) :=
    funext fun y ↦ hs.value_eq v inf_le_left inf_le_right y.property
  intro y hy
  have hh : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (hs.value v ∘ (Subtype.val : W → X))
      (⟨y, hy⟩ : W) := by
    rw [he]
    exact (ContMDiffMap.contMDiff _).contMDiffAt
  exact (contMDiffAt_subtype_iff.mp hh).contMDiffWithinAt

theorem IsFrame.value_self (hx : x ∈ U) : hs.value s x = 1 := by
  rw [hs.value_eq s le_rfl le_rfl hx, IsFrame.coeff_frame]
  rfl

theorem IsFrame.value_change {t : onOpen N Z} (ht : IsFrame N t)
    (hU : x ∈ U) (hZ : x ∈ Z) (hV : x ∈ V) :
    ht.value v x = ht.value s x * hs.value v x := by
  let D := V ⊓ U ⊓ Z
  have hx : x ∈ D := ⟨⟨hV, hU⟩, hZ⟩
  have i : D ≤ U := inf_le_left.trans inf_le_right
  have j : D ≤ Z := inf_le_right
  have k : D ≤ V := inf_le_left.trans inf_le_left
  rw [ht.value_eq v k j hx, ht.value_eq s i j hx, hs.value_eq v k i hx,
    hs.coeff_change i ht j]
  rfl

theorem IsFrame.value_restrict (i : W ≤ V) (hU : x ∈ U) (hW : x ∈ W) :
    hs.value (HolomorphicModule.restrict N i v) x = hs.value v x := by
  have h : x ∈ W ⊓ U := ⟨hW, hU⟩
  rw [hs.value_eq _ inf_le_left inf_le_right h, restrict_restrict,
    hs.value_eq v (inf_le_left.trans i) inf_le_right h]

end ComplexGeometry.HolomorphicModule
