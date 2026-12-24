import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinMarkedNormalizer
import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.FiniteWPLaw

/-! The original finite WP geometry witnesses determine the native angle
tree uniquely almost everywhere, independently of their measure proof. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External WP.External.HyperbolicPacking

namespace WP.V5.Brownian.BC.Geometry
open Common WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint

private theorem cast_labelMap_root (N M : ℕ) (h : M = N) (p : Equiv.Perm (Fin N)) :
    Fin.cast (congrArg (fun n => n + 2) h.symm) (labelMap N p 0) = 0 := by
  subst M
  rfl

private theorem cast_labelMap_origin (N M : ℕ) (h : M = N) (p : Equiv.Perm (Fin N)) :
    Fin.cast (congrArg (fun n => n + 2) h.symm) (labelMap N p ⟨N + 1, by omega⟩) =
      ⟨M + 1, by omega⟩ := by
  subst M
  apply Fin.ext
  simp [labelMap]

private theorem map_conj_actual_deck_eq_of_mem_iff (Γ Λ : SurfaceGroup) (a : PSL2)
    (h : ∀ g : PSL2, g ∈ Deck Γ ↔ (a * g * a⁻¹) ∈ Deck Λ) :
    Γ.val.group.map (MulAut.conj a).toMonoidHom = Λ.val.group := by
  apply Subgroup.ext
  intro g
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (h x).mp hx
  · intro hg
    let x := a⁻¹ * g * a
    have he : a * x * a⁻¹ = g := by dsimp only [x]; group
    exact ⟨x,(h x).mpr (he.symm ▸ hg),he⟩

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}

set_option maxHeartbeats 2400000 in
-- Compare their actual PSL deck data at the same original WP moduli point.
/-- The original finite WP peripheral and deck conditions determine the
same native tree for almost every moduli point in any two dictionaries. -/
theorem actual_finite_wp_encoding_tree_eq_ae
    {B : SourceBundle A hc} {N : ℕ} {hs : WP.Stable 0 (N + 2)}
    {W : ClassicalWPTypeSource B 0 (N + 2) hs} {F : ClassicalFiniteGeometrySource}
    (D E : ClassicalFiniteWPDictionary B N hs W F) (hN : 2 ≤ N) :
    ∀ᵐ X ∂G.wpMeasure 0 (N + 2) (fun _ => 0), (D.encode X).1 = (E.encode X).1 := by
  filter_upwards [D.geometry_ae,E.geometry_ae] with X hD hE
  obtain ⟨ht,hT,a,hA,hMarkA⟩ := hD
  obtain ⟨hs',hS,b,hB,hMarkB⟩ := hE
  let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
  let s : StrictFiniteTree 0 := ⟨(E.encode X).1,hs'⟩
  let R := F.realize t
  let S := F.realize s
  let Γ := B.group 0 (N + 2) hs X
  let Λ := actualGroup R.geometry.atlas R.geometry.holonomy
  let Δ := actualGroup S.geometry.atlas S.geometry.holonomy
  let C := W.sourceCusps X
  let i : Fin (N + 2) := ⟨N + 1, by omega⟩
  let it : Fin (t.val.1.numLeaves + 2) := ⟨t.val.1.numLeaves + 1, by omega⟩
  let is : Fin (s.val.1.numLeaves + 2) := ⟨s.val.1.numLeaves + 1, by omega⟩
  have hA' : Γ.val.group.map (MulAut.conj a).toMonoidHom = Λ.val.group :=
    map_conj_actual_deck_eq_of_mem_iff Γ Λ a hA
  have hB' : Γ.val.group.map (MulAut.conj b).toMonoidHom = Δ.val.group :=
    map_conj_actual_deck_eq_of_mem_iff Γ Δ b hB
  have hAp : ∃ d : Deck Λ, a * (C.peripheral.generator i : PSL2) * a⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator it : PSL2) * (d : PSL2)⁻¹ := by
    obtain ⟨d,hd,h⟩ := hMarkA i
    rw [cast_labelMap_origin N _ hT (D.encode X).2] at h
    exact ⟨⟨d,hd⟩,h⟩
  have hBp : ∃ d : Deck Δ, b * (C.peripheral.generator i : PSL2) * b⁻¹ =
      (d : PSL2) * (S.cusps.peripheral.generator is : PSL2) * (d : PSL2)⁻¹ := by
    obtain ⟨d,hd,h⟩ := hMarkB i
    rw [cast_labelMap_origin N _ hS (E.encode X).2] at h
    exact ⟨⟨d,hd⟩,h⟩
  have hAq : ∃ d : Deck Λ, a * (C.peripheral.generator 0 : PSL2) * a⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator 0 : PSL2) * (d : PSL2)⁻¹ := by
    obtain ⟨d,hd,h⟩ := hMarkA 0
    rw [cast_labelMap_root N _ hT (D.encode X).2] at h
    exact ⟨⟨d,hd⟩,h⟩
  have hBq : ∃ d : Deck Δ, b * (C.peripheral.generator 0 : PSL2) * b⁻¹ =
      (d : PSL2) * (S.cusps.peripheral.generator 0 : PSL2) * (d : PSL2)⁻¹ := by
    obtain ⟨d,hd,h⟩ := hMarkB 0
    rw [cast_labelMap_root N _ hS (E.encode X).2] at h
    exact ⟨⟨d,hd⟩,h⟩
  exact congrArg Subtype.val
    (actual_finite_tree_eq_of_shared_marked_psl_surface t s R S
      (hT.symm ▸ hN) (hS.symm ▸ hN) Γ (C.peripheral.generator i) (C.peripheral.generator 0)
      a b hA' hB' hAp hBp hAq hBq)

private def nonrootLabelSlot {N : ℕ} (i : Fin N) : Fin (N + 2) :=
  ⟨i.val + 1, by omega⟩

private theorem labelMap_nonrootLabelSlot (N : ℕ) (p : Equiv.Perm (Fin N)) (i : Fin N) :
    labelMap N p (nonrootLabelSlot i) = nonrootLabelSlot (p i) := by
  have h₀ : (i.val + 1) ≠ 0 := by omega
  have h₁ : (i.val + 1) ≠ N + 1 := by omega
  simp only [labelMap,nonrootLabelSlot,h₀,h₁,↓reduceDIte]
  rfl

set_option maxHeartbeats 2600000 in
-- The normalizer fixing the two distinguished original cusps is deck, so every label agrees.
/-- The actual finite WP geometry witnesses determine the entire
original labelled encoding almost everywhere. -/
theorem actual_finite_wp_labelled_encoding_eq_ae
    {B : SourceBundle A hc} {N : ℕ} {hs : WP.Stable 0 (N + 2)}
    {W : ClassicalWPTypeSource B 0 (N + 2) hs} {F : ClassicalFiniteGeometrySource}
    (D E : ClassicalFiniteWPDictionary B N hs W F) (hN : 2 ≤ N) :
    ∀ᵐ X ∂G.wpMeasure 0 (N + 2) (fun _ => 0), D.encode X = E.encode X := by
  filter_upwards [D.geometry_ae,E.geometry_ae,actual_finite_wp_encoding_tree_eq_ae D E hN]
    with X hD hE hTree
  generalize D.encode X = u at hD hTree ⊢
  generalize E.encode X = v at hE hTree ⊢
  obtain ⟨tD,σ⟩ := u
  obtain ⟨tE,τ⟩ := v
  change tD = tE at hTree
  subst tE
  obtain ⟨ht,hT,a,hA,hMarkA⟩ := hD
  obtain ⟨_,_,b,hB,hMarkB⟩ := hE
  let t : StrictFiniteTree 0 := ⟨tD,ht⟩
  let R := F.realize t
  let Γ := B.group 0 (N + 2) hs X
  let Λ := actualGroup R.geometry.atlas R.geometry.holonomy
  let C := W.sourceCusps X
  let i : Fin (N + 2) := ⟨N + 1, by omega⟩
  let it : Fin (t.val.1.numLeaves + 2) := ⟨t.val.1.numLeaves + 1, by omega⟩
  have hA' : Γ.val.group.map (MulAut.conj a).toMonoidHom = Λ.val.group :=
    map_conj_actual_deck_eq_of_mem_iff Γ Λ a hA
  have hB' : Γ.val.group.map (MulAut.conj b).toMonoidHom = Λ.val.group :=
    map_conj_actual_deck_eq_of_mem_iff Γ Λ b hB
  have hAp : ∃ d : Deck Λ, a * (C.peripheral.generator i : PSL2) * a⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator it : PSL2) * (d : PSL2)⁻¹ := by
    obtain ⟨d,hd,h⟩ := hMarkA i
    rw [cast_labelMap_origin N _ hT σ] at h
    exact ⟨⟨d,hd⟩,h⟩
  have hBp : ∃ d : Deck Λ, b * (C.peripheral.generator i : PSL2) * b⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator it : PSL2) * (d : PSL2)⁻¹ := by
    obtain ⟨d,hd,h⟩ := hMarkB i
    rw [cast_labelMap_origin N _ hT τ] at h
    exact ⟨⟨d,hd⟩,h⟩
  have hAq : ∃ d : Deck Λ, a * (C.peripheral.generator 0 : PSL2) * a⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator 0 : PSL2) * (d : PSL2)⁻¹ := by
    obtain ⟨d,hd,h⟩ := hMarkA 0
    rw [cast_labelMap_root N _ hT σ] at h
    exact ⟨⟨d,hd⟩,h⟩
  have hBq : ∃ d : Deck Λ, b * (C.peripheral.generator 0 : PSL2) * b⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator 0 : PSL2) * (d : PSL2)⁻¹ := by
    obtain ⟨d,hd,h⟩ := hMarkB 0
    rw [cast_labelMap_root N _ hT τ] at h
    exact ⟨⟨d,hd⟩,h⟩
  apply congrArg (Prod.mk tD)
  apply Equiv.ext
  intro k
  let L (j : Fin N) : Fin (t.val.1.numLeaves + 2) :=
    Fin.cast (congrArg (fun n => n + 2) hT.symm) (nonrootLabelSlot j)
  have hAr : ∃ d : Deck Λ, a * (C.peripheral.generator (nonrootLabelSlot k) : PSL2) * a⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator (L (σ k)) : PSL2) * (d : PSL2)⁻¹ := by
    obtain ⟨d,hd,h⟩ := hMarkA (nonrootLabelSlot k)
    rw [labelMap_nonrootLabelSlot] at h
    exact ⟨⟨d,hd⟩,h⟩
  have hBr : ∃ d : Deck Λ, b * (C.peripheral.generator (nonrootLabelSlot k) : PSL2) * b⁻¹ =
      (d : PSL2) * (R.cusps.peripheral.generator (L (τ k)) : PSL2) * (d : PSL2)⁻¹ := by
    obtain ⟨d,hd,h⟩ := hMarkB (nonrootLabelSlot k)
    rw [labelMap_nonrootLabelSlot] at h
    exact ⟨⟨d,hd⟩,h⟩
  have hL := actual_finite_label_eq_of_shared_marked_psl_surface t R (hT.symm ▸ hN) Γ
    (C.peripheral.generator i) (C.peripheral.generator 0)
    (C.peripheral.generator (nonrootLabelSlot k)) a b (L (σ k)) (L (τ k))
    hA' hB' hAp hBp hAq hBq hAr hBr
  have hVal := congrArg (fun j : Fin (t.val.1.numLeaves + 2) => j.val) hL
  change (σ k).val + 1 = (τ k).val + 1 at hVal
  exact Fin.ext (Nat.add_right_cancel hVal)

end WP.V5.Brownian.BC.Geometry
