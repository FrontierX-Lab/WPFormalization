import Papers.WP.Proof.Local.DisjointCarriers.SewnPieceReadout

/-! A prescribed pair-of-pants component needs no additional chamber holonomy
comparison once its original labelled cut has been realized. Its existing
fixed-length Fenchel–Nielsen chart has dimension zero. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Statements WP.V5.GenuineChildCut WP.V5.ReindexedCut
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {S : SourceBundle A hc}
  (W₀ : ClassicalWPSource S) (Slices : ClassicalBorderedSlices W₀)

include Slices in
theorem fixed_border_source_subsingleton_of_zero_pants_dimension
    {g n : ℕ} (hg : Stable g n) {L : Fin n → ℝ} (hL : ∀ i, 0 ≤ L i)
    (hd : pantsDimension g n = 0) : Subsingleton (G.Moduli g n L) := by
  let D := Slices.typeSource g n hg
  let E := D.toOriginal L hL
  let F := (D.family.coordinates L hL).chart
  letI : IsEmpty (Fin (pantsDimension g n)) :=
    hd.symm ▸ (inferInstance : IsEmpty (Fin 0))
  have hcoords (Y Z : WP.V5.Local.FN.PositiveFNDomain g n) : Y = Z := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> exact isEmptyElim i
  constructor
  intro Y Z
  obtain ⟨Y₀, hY⟩ := Quot.exists_rep (E.symm Y)
  obtain ⟨Z₀, hZ⟩ := Quot.exists_rep (E.symm Z)
  apply E.symm.injective
  rw [← hY, ← hZ]
  exact congrArg (BorderedWP.forgetMarking _ _)
    (F.injective (hcoords (F (BorderedWP.toMarkedClass Y₀)) (F (BorderedWP.toMarkedClass Z₀))))

variable {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
  (p : ActualPoint A hc β D W)
  (a : MulticurveCutData.Isomorphism (actualDescriptor A hc β D W p) D)
  (c : Fin (actualDescriptor A hc β D W p).components)

local notation "v" => a.vertexEquiv c
local notation "L" => D.boundaryLengths (actualLengths A hc β D W p).val v

/-- Realizing the prescribed cut already realizes every prescribed
zero-dimensional bordered component, with the actual labelled geometry. -/
theorem actual_prescribed_zero_dimension_piece_identification (hg : Stable g n)
    (hd : pantsDimension (D.genus v) (D.boundaryCount v) = 0)
    (Y : G.Moduli (D.genus v) (D.boundaryCount v) L) :
    ReindexedPieceIdentification A hc β D W W₀ Slices st p a c Y := by
  obtain ⟨Z, hZ⟩ := exists_actual_piece_identification A hc W₀ Slices D W β st hg p a c
  have hsub := fixed_border_source_subsingleton_of_zero_pants_dimension W₀ Slices (st v)
    (cutLengthFace D (actualLengths A hc β D W p) v).nonnegative hd
  exact (hsub.elim Z Y) ▸ hZ

/-- With an actual forward marked cut, equality in the same child FN chart
transfers the whole source readout to a prescribed marked representation.
This applies in arbitrary pants dimension. -/
theorem actual_prescribed_piece_identification_of_fn_coordinates (hg : Stable g n) :
    let D₀ := Slices.typeSource (D.genus v) (D.boundaryCount v) (st v)
    let hL := (cutLengthFace D (actualLengths A hc β D W p) v).nonnegative
    let F := (D₀.family.coordinates L hL).chart
    ∃ u : WP.V5.Local.FN.PositiveFNDomain (D.genus v) (D.boundaryCount v),
      ∀ ρ : PieceRepresentation W₀ D st (actualLengths A hc β D W p).val v,
        F (BorderedWP.toMarkedClass ρ) = u →
        ReindexedPieceIdentification A hc β D W W₀ Slices st p a c
          (D₀.toOriginal L hL (BorderedWP.toModuli ρ)) := by
  dsimp only
  let D₀ := Slices.typeSource (D.genus v) (D.boundaryCount v) (st v)
  let hL := (cutLengthFace D (actualLengths A hc β D W p) v).nonnegative
  let F := (D₀.family.coordinates L hL).chart
  obtain ⟨_,h⟩ := exists_actual_piece_identification A hc W₀ Slices D W β st hg p a c
  rcases h with ⟨σ,C,_,hGenus,hBoundary,hCusp⟩
  refine ⟨F (BorderedWP.toMarkedClass σ),fun ρ hρ => ⟨σ,C,?_,hGenus,hBoundary,hCusp⟩⟩
  exact congrArg (fun Z => D₀.toOriginal L hL (BorderedWP.forgetMarking _ _ Z))
    (F.injective hρ.symm)

include st in
/-- The original edge lengths and twists and all child FN coordinates occupy
exactly the slots of the parent FN coordinate domain. This is the parameter
step before identifying the slots with an adapted parent pants system. -/
theorem prescribed_parent_fn_parameters (hg : Stable g n)
    (hEuler : (∑ c : Fin D.components, D.genus c) + r + 1 = g + D.components) :
    ∃ E : (Fin r ⊕ (Σ c : Fin D.components, Fin (pantsDimension (D.genus c) (D.boundaryCount c)))) ≃
        Fin (pantsDimension g n),
      ∀ (x : PositiveLengths r) (τ : Fin r → ℝ)
        (u : ∀ c : Fin D.components, WP.V5.Local.FN.PositiveFNDomain (D.genus c) (D.boundaryCount c)),
      ∃ z : WP.V5.Local.FN.PositiveFNDomain g n,
        (∀ e, z.val.1 (E (Sum.inl e)) = x.val e ∧ z.val.2 (E (Sum.inl e)) = τ e) ∧
        ∀ c i, z.val.1 (E (Sum.inr ⟨c,i⟩)) = (u c).val.1 i ∧
          z.val.2 (E (Sum.inr ⟨c,i⟩)) = (u c).val.2 i := by
  have hChild (c : Fin D.components) :
      pantsDimension (D.genus c) (D.boundaryCount c) + 3 = 3 * D.genus c + D.boundaryCount c := by
    have hs := st c
    unfold Stable pantsDimension at *
    omega
  have hSum := congrArg (fun f : Fin D.components → ℕ => ∑ c, f c) (funext hChild)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum] at hSum
  rw [D.sum_boundaryCount] at hSum
  change (∑ c : Fin D.components, pantsDimension (D.genus c) (D.boundaryCount c)) +
    D.components * 3 = 3 * (∑ c : Fin D.components, D.genus c) + (n + 2 * r) at hSum
  have hParent : pantsDimension g n + 3 = 3 * g + n := by
    unfold Stable pantsDimension at *
    omega
  let I := Fin r ⊕ (Σ c : Fin D.components, Fin (pantsDimension (D.genus c) (D.boundaryCount c)))
  have hCard : Fintype.card I = Fintype.card (Fin (pantsDimension g n)) := by
    simp only [I,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
    omega
  let E : I ≃ Fin (pantsDimension g n) := Fintype.equivOfCardEq hCard
  refine ⟨E,fun x τ u => ?_⟩
  let coord : I → ℝ × ℝ
    | Sum.inl e => (x.val e,τ e)
    | Sum.inr ⟨c,i⟩ => ((u c).val.1 i,(u c).val.2 i)
  let z : WP.V5.Local.FN.PositiveFNDomain g n :=
    ⟨(fun j => (coord (E.symm j)).1,fun j => (coord (E.symm j)).2),by
      intro j
      change 0 < (coord (E.symm j)).1
      cases he : E.symm j with
      | inl e => simpa only [he,coord] using x.property e
      | inr ci => simpa only [he,coord] using (u ci.1).property ci.2⟩
  refine ⟨z,fun e => ?_,fun c i => ?_⟩ <;> simp only [z,Equiv.symm_apply_apply,coord,and_self]

end WP.V5.Stage1.DisjointCarriers
