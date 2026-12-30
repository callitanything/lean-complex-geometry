module

public import ComplexGeometry.Analysis.Dolbeault.FirstJet
public import ComplexGeometryHRR.FirstJetOperator
public import AtiyahSinger.Analysis.GlobalDifferentialOperator
public import ComplexGeometry.Analysis.Dolbeault.SectionOperator
public import AtiyahSinger.Geometry.ComplexBundle

@[expose] public section

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ComplexGeometry.DolCoordinates
open scoped Manifold ContDiff
namespace IndexInterop.SectionModel

variable {X : Type} [TopologicalSpace X] {n r : ℕ}
  {A : Atlas X} {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  (b : A.Pure n) (P : HolBundle.Presentation A V r)
  {I : Type} [Fintype I] (p : ℕ) (q : I → ℕ)
  {k : ℕ} (e : EuclideanSpace ℂ (Fin k) ≃L[ℂ] ProductModel (n := n) (r := r) p q)

theorem externalBundle :
    letI := ComplexGeometry.DolbeaultRealAtlas.charted b
    AtiyahSinger.IsSmoothComplexBundle (n := n*2) (r := k) (productCore b P p q e).Fiber := by
  let := ComplexGeometry.DolbeaultRealAtlas.charted b
  constructor
  intro t u ht hu
  exact productCore_atlas_smooth b P p q e t u

theorem sameSections :
    letI := ComplexGeometry.DolbeaultRealAtlas.charted b
    smoothSections b P p q e = AtiyahSinger.smoothSections (n := n*2) (r := k)
      (productCore b P p q e).Fiber := by
  let := ComplexGeometry.DolbeaultRealAtlas.charted b
  apply Submodule.ext
  intro s
  constructor
  · intro hs t ht
    have h := ht.out
    change t ∈ Set.range (productCore b P p q e).localTriv at h
    obtain ⟨i,rfl⟩ := h
    exact hs i
  · intro hs i
    exact hs ((productCore b P p q e).localTriv i) ⟨⟨i,rfl⟩⟩

noncomputable def toExternalSections :
    letI := ComplexGeometry.DolbeaultRealAtlas.charted b
    (∀ i, P.Form ⊤ p (q i)) ≃ₗ[ℂ]
      AtiyahSinger.smoothSections (n := n*2) (r := k) (productCore b P p q e).Fiber := by
  let := ComplexGeometry.DolbeaultRealAtlas.charted b
  exact (formsEquivSmoothSections b P p q e).trans (LinearEquiv.ofEq _ _ (sameSections b P p q e))


end IndexInterop.SectionModel

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ComplexGeometry ComplexGeometry.DolCoordinates ComplexGeometry.FrechetOperator
open scoped ContDiff Manifold

noncomputable section

namespace IndexInterop

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {n r : ℕ} {A : Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  (b : A.Pure n) (P : HolBundle.Presentation A V r)
  (g : Fundamental.Metric b) (h : P.Metric) (p : ℕ)
  {ke ko : ℕ}
  (ee : Model ke ≃L[ℂ] ProductModel (n := n) (r := r) p (fun i : Fin (n+1) ↦ evenDegree i))
  (eo : Model ko ≃L[ℂ] ProductModel (n := n) (r := r) p (fun i : Fin (n+1) ↦ evenDegree i + 1))

local notation "E" => VectorBundleCore.Fiber (productCore b P p (fun i : Fin (n+1) ↦ evenDegree i) ee)
local notation "F" => VectorBundleCore.Fiber (productCore b P p (fun i : Fin (n+1) ↦ evenDegree i + 1) eo)

def transported :
    letI := DolbeaultRealAtlas.charted b
    AtiyahSinger.smoothSections (n := n*2) (r := ke) E →ₗ[ℂ]
      AtiyahSinger.smoothSections (n := n*2) (r := ko) F := by
  let := DolbeaultRealAtlas.charted b
  let a := LinearEquiv.ofEq _ _ (IndexInterop.SectionModel.sameSections b P p _ ee).symm
  let z := LinearEquiv.ofEq _ _ (IndexInterop.SectionModel.sameSections b P p _ eo)
  exact z.toLinearMap.comp ((sectionOperator b P g h p ee eo).comp a.toLinearMap)

theorem kills :
    letI := DolbeaultRealAtlas.charted b
    KillsZeroJet E F (transported b P g h p ee eo) := by
  let := DolbeaultRealAtlas.charted b
  intro c hc y hy u hu hd s
  let a := LinearEquiv.ofEq _ _ (IndexInterop.SectionModel.sameSections b P p _ ee).symm
  change (sectionOperator b P g h p ee eo (a (action E s u))).val y = 0
  exact DolFirstJet.sectionOperator_zero_jet_of_values (b := b) P g h p ee eo (φ := u.val)
    u.property c hc y hy hu hd (a s) (a (action E s u)) (fun _ ↦ rfl)

def differential :
    letI := DolbeaultRealAtlas.charted b
    AtiyahSinger.DifferentialOperator (n := n*2) (r := ke) (q := ko) E F 1 := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := IndexInterop.SectionModel.externalBundle b P p _ ee
  exact ⟨transported b P g h p ee eo, differential_of_jet E F _ (kills b P g h p ee eo)⟩

theorem change_submodules {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] {S S' : Submodule ℂ V} {T T' : Submodule ℂ W}
    (a : S' = S) (z : T = T') (D : S →ₗ[ℂ] T) :
    ((LinearEquiv.ofEq _ _ z).toLinearMap.comp
      (D.comp (LinearEquiv.ofEq _ _ a).toLinearMap)).index = D.index := by
  subst S'
  subst T'
  rfl

theorem differential_index :
    letI := DolbeaultRealAtlas.charted b
    (differential b P g h p ee eo).toLinearMap.index = ∑ j ∈ Finset.range (n+1),
      (-1 : ℤ)^j * Module.finrank ℂ (HolBundle.Presentation.Dolbeault.Dol P p j) := by
  let := DolbeaultRealAtlas.charted b
  exact (change_submodules (IndexInterop.SectionModel.sameSections b P p _ ee).symm
    (IndexInterop.SectionModel.sameSections b P p _ eo) (sectionOperator b P g h p ee eo)).trans
      (sectionOperator_index_eq_sum b P g h p ee eo)

theorem model_index :
    letI := DolbeaultRealAtlas.charted b
    (differential b P g h p
      (euclideanModelEquiv (n := n) (r := r) p (fun i : Fin (n+1) ↦ evenDegree i))
      (euclideanModelEquiv (n := n) (r := r) p (fun i : Fin (n+1) ↦ evenDegree i + 1))
    ).toLinearMap.index = ∑ j ∈ Finset.range (n+1),
      (-1 : ℤ)^j * Module.finrank ℂ (HolBundle.Presentation.Dolbeault.Dol P p j) :=
  differential_index b P g h p _ _


end IndexInterop
