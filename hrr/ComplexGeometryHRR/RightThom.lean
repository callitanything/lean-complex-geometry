module

public import AtiyahSinger.Topology.BundleThom
public import AtiyahSinger.Topology.HermitianSupportedThom
public import AtiyahSinger.Topology.SupportTensorAction

@[expose] public section

/-!
A coefficient is in degree zero. Put it on the right when comparing
a boundary square with the supported exterior Thom homomorphism.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle
open scoped TensorProduct InnerProductSpace

attribute [local instance] sumTopology exteriorTopology exteriorParityTopology
  isFiniteRank_exteriorParity t2Space_totalSpace locallyCompactSpace_totalSpace
  isFiniteRank_pullback tensorTopology isFiniteRank_tensor isFiniteRank_restrict

universe u
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  (E : X → Type u) [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  (hinner : Continuous (fun z : TotalSpace Unit (E ×ᵇ E) ↦ inner ℂ z.snd.1 z.snd.2))
  (W : X → Type u) [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  [TopologicalSpace (TotalSpace Unit W)] [IsFiniteRank W]

local notation "Z" => TotalSpace Unit E
local notation "projE" => (ContinuousMap.mk (π Unit E) (continuous_proj (E := E)) : C(Z, X))
local notation "P₀" => fun x : X ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 0
local notation "P₁" => fun x : X ↦ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (E x)) 1
local notation "Even" => ((π Unit E) *ᵖ (P₀))
local notation "Odd" => ((π Unit E) *ᵖ (P₁))
local notation "Coeff" => ((π Unit E) *ᵖ W)
local notation "TwEv" => (fun z : Z ↦ Even z ⊗[ℂ] Coeff z)
local notation "TwOd" => (fun z : Z ↦ Odd z ⊗[ℂ] Coeff z)

local instance : IsFiniteRank Even := isFiniteRank_pullback (E := P₀) projE
local instance : IsFiniteRank Odd := isFiniteRank_pullback (E := P₁) projE
local instance : IsFiniteRank Coeff := isFiniteRank_pullback (E := W) projE

/-- Compare the exterior definition and the supported map used by the
fiber integral, with the actual coefficient bundle as input. -/
theorem right_thom_class :
    ((exteriorThomTriple E hinner).tensorRight Coeff).compactSupportClass =
      (ContinuousHermitianMetric.ofInnerProduct E hinner).supportedThomHom
        ((compactSupportKZeroCompactEquiv X).symm (kZeroClass W)) := by
  rw [ContinuousHermitianMetric.supportedThomHom_ofInnerProduct,
    supportedThomHom_compact, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.apply_symm_apply]
  exact CompactSupportTriple.compactSupportClass_tensorRight_pullback W
    (exteriorThomTriple E hinner) projE

omit [T2Space X] in
/-- Evaluate the actual exterior boundary tensored with the identity. -/
theorem right_thom_boundary
    (z : (((exteriorThomTriple E hinner).tensorRight Coeff).controlᶜ : Set Z))
    (u : Even z) (w : Coeff z) :
    ((exteriorThomTriple E hinner).tensorRight Coeff).boundary.linearEquiv z
      (u ⊗ₜ[ℂ] w) = cliffordSymbolParity z.val.snd 0 u ⊗ₜ[ℂ] w := by
  let L : Even z ≃ₗ[ℂ] Odd z := (exteriorThomTriple E hinner).boundary.linearEquiv z
  exact TensorProduct.congr_tmul L (LinearEquiv.refl ℂ (Coeff z)) u w

omit [T2Space X] in
include hinner in
/-- A boundary on the two twisted pullbacks is determined by its action
on pure tensors. No choice of basis for the coefficient is needed. -/
theorem right_thom_unique
    (a : CompactSupportTriple TwEv TwOd)
    (hK : a.control = {z : Z | z.snd = 0})
    (ha : ∀ (z : (a.controlᶜ : Set Z)) (u : Even z) (w : Coeff z),
      a.boundary.linearEquiv z (u ⊗ₜ[ℂ] w) = cliffordSymbolParity z.val.snd 0 u ⊗ₜ[ℂ] w) :
    a = (exteriorThomTriple E hinner).tensorRight Coeff := by
  cases a with
  | mk K hK' b =>
    change K = _ at hK
    subst K
    have hb : b = ((exteriorThomTriple E hinner).tensorRight Coeff).boundary := by
      apply Iso.ext
      intro z
      let c : TwEv z ≃ₗ[ℂ] TwOd z := b.linearEquiv z
      let d : TwEv z ≃ₗ[ℂ] TwOd z :=
        ((exteriorThomTriple E hinner).tensorRight Coeff).boundary.linearEquiv z
      have h : c.toLinearMap = d.toLinearMap :=
        TensorProduct.ext' fun u w ↦
          (ha z u w).trans (right_thom_boundary E hinner W z u w).symm
      exact LinearEquiv.ext fun v ↦ LinearMap.congr_fun h v
    cases hb
    rfl

variable {A B : TotalSpace Unit E → Type u}
  [∀ z, AddCommGroup (A z)] [∀ z, Module ℂ (A z)]
  [TopologicalSpace (TotalSpace Unit A)] [IsFiniteRank A]
  [∀ z, AddCommGroup (B z)] [∀ z, Module ℂ (B z)]
  [TopologicalSpace (TotalSpace Unit B)] [IsFiniteRank B]

/-- A global change of frames reduces the supported class comparison to
an equality on pure tensors off zero, with the original compact control. -/
theorem class_of_twisted_square
    (a : CompactSupportTriple A B)
    (hK : a.control = {z : Z | z.snd = 0})
    (e : Iso A TwEv) (f : Iso B TwOd)
    (ha : ∀ (z : (a.controlᶜ : Set Z)) (u : Even z) (w : Coeff z),
      f.linearEquiv z (a.boundary.linearEquiv z (e.symm.linearEquiv z (u ⊗ₜ[ℂ] w))) =
        cliffordSymbolParity z.val.snd 0 u ⊗ₜ[ℂ] w) :
    a.compactSupportClass =
      (ContinuousHermitianMetric.ofInnerProduct E hinner).supportedThomHom
        ((compactSupportKZeroCompactEquiv X).symm (kZeroClass W)) := by
  have h := right_thom_unique E hinner W (a.congr e f) hK ha
  rw [← a.compactSupportClass_congr e f, h]
  exact right_thom_class E hinner W


end IndexInterop
