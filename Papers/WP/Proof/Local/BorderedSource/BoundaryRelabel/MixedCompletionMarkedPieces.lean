import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedCompletionOriginalSlots
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedCompletionPantsSlots
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeRelabelling
import Papers.WP.Proof.Local.GenuineCutModuli.Objects

/-! Supply the actual marked children for the original cofinite sewing
theorem, retaining every original represented chamber group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.Statements
open WP.V5.GenuineChildCut

variable {a k r : ℕ} (D : MulticurveCutData (a+k) r)
local notation "C" => mixedChamberCofiniteCompletion D
local notation "old" => Fin.castAdd k
local notation "added" => Fin.natAdd D.components

private theorem completion_original_genus (c : Fin D.components) :
    (C).genus (old c) = D.genus c := by
  simp only [mixedChamberCofiniteCompletion,Fin.addCases_left]

/-- A stable original chamber remains stable in the cofinite completion,
and each added child is a true two-cusp genus-zero pair of pants. -/
theorem completion_piece_stable (st : ∀ c : Fin D.components,
    WP.Stable (D.genus c) (D.boundaryCount c)) :
    ∀ c : Fin (C).components, WP.Stable ((C).genus c) ((C).boundaryCount c) := by
  intro c
  refine Fin.addCases ?_ ?_ c
  · intro d
    simpa only [completion_original_genus,completion_original_boundaryCount] using st d
  · intro i
    rw [completion_pants_genus,completion_pants_boundaryCount]
    decide

/-- Original mixed lengths in the original ordered boundary vector. -/
def originalMixedPieceLengths (x : Fin r → ℝ) (L : Fin k → ℝ) (c : Fin D.components) :
    Fin (D.boundaryCount c) → ℝ :=
  originalMixedBoundaryLength D c x L ∘ (Fintype.equivFin (D.Boundary c)).symm

private def completionOriginalSlots (c : Fin D.components) :
    Fin ((C).boundaryCount (old c)) ≃ Fin (D.boundaryCount c) :=
  (Fintype.equivFin ((C).Boundary (old c))).symm.trans
    ((originalBoundaryCompletionEquiv D c).symm.trans (Fintype.equivFin (D.Boundary c)))

theorem completion_original_piece_lengths (x : Fin r → ℝ) (L : Fin k → ℝ) (c : Fin D.components) :
    (C).boundaryLengths (mixedChamberCompletionEdgeLengths x L) (old c) =
      originalMixedPieceLengths D x L c ∘ completionOriginalSlots D c := by
  funext i
  obtain ⟨b,rfl⟩ := ((originalBoundaryCompletionEquiv D c).trans
    (Fintype.equivFin ((C).Boundary (old c)))).surjective i
  let e := Fintype.equivFin ((C).Boundary (old c))
  let f := Fintype.equivFin (D.Boundary c)
  let b' := (originalBoundaryCompletionEquiv D c) b
  have hRight : (originalMixedPieceLengths D x L c ∘ completionOriginalSlots D c) (e b') =
      originalMixedBoundaryLength D c x L b := by
    change originalMixedBoundaryLength D c x L
      (f.symm (f ((originalBoundaryCompletionEquiv D c).symm (e.symm (e b'))))) = _
    rw [e.symm_apply_apply,f.symm_apply_apply]
    exact congrArg (originalMixedBoundaryLength D c x L)
      ((originalBoundaryCompletionEquiv D c).symm_apply_apply b)
  exact (completion_original_boundaryLength D c x L b).trans hRight.symm

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)

private theorem retarget_original_mixed_piece
    {g n g' n' : ℕ} (hg : g' = g) (hn : n' = n)
    (st : Stable g n) (st' : Stable g' n')
    (L : Fin n → ℝ) (L' : Fin n' → ℝ) (e : Fin n' ≃ Fin n) (hL : L' = L ∘ e)
    (rho : BorderedWP.MarkedRepresentation (W.typeData g n st).referencePeripheral L) :
    ∃ tau : BorderedWP.MarkedRepresentation (W.typeData g' n' st').referencePeripheral L',
      Deck (BorderedWP.markedImage tau) = Deck (BorderedWP.markedImage rho) := by
  subst g' n' L'
  obtain ⟨p⟩ := nonempty_peripheralRelabelling (W.typeData g n st).referencePeripheral e
  let tau := p.move (W.typeData g n st).referencePeripheral L rho
  refine ⟨tau,?_⟩
  ext y
  change y ∈ tau.val.hom.range ↔ y ∈ rho.val.hom.range
  change (∃ b, rho.val.hom (p.deck b) = y) ↔ ∃ b, rho.val.hom b = y
  exact ⟨fun ⟨b,hb⟩ => ⟨p.deck b,hb⟩,fun ⟨b,hb⟩ =>
    ⟨p.deck.symm b,by simpa only [MulEquiv.apply_symm_apply] using hb⟩⟩

/-- Geometric existence of the original marked pair of pants with two
cusps and a prescribed positive third boundary length. -/
def HasMarkedTwoCuspPants : Prop :=
  ∀ s : ℝ, 0 < s → Nonempty (BorderedWP.MarkedRepresentation
    (W.typeData 0 3 (by decide)).referencePeripheral (fun j => if j = 2 then s else 0))

/-- The existing classical coordinate source supplies its actual two-cusp
pants on every positive third boundary length. -/
theorem hasMarkedTwoCuspPants_of_classicalBorderedSlices (J : ClassicalBorderedSlices W) :
    HasMarkedTwoCuspPants W := by
  intro s hs
  let h : Stable 0 3 := by decide
  let L : Fin 3 → ℝ := fun j => if j = 2 then s else 0
  have hL (j : Fin 3) : 0 ≤ L j := by
    unfold L
    split <;> first | exact hs.le | exact le_rfl
  let C₀ := (J.typeSource 0 3 h).family.coordinates L hL
  let x : PositiveFNDomain 0 3 := ⟨(fun _ => 1,fun _ => 0),fun _ => by norm_num⟩
  obtain ⟨rho,_⟩ := Quot.exists_rep (C₀.chart.symm x)
  exact ⟨rho⟩

/-- The cofinite completion needs only actual marked pairs of pants for
the new vertices. The original vertices keep their own represented groups. -/
theorem exists_mixed_completion_marked_pieces_of_two_cusp_pants
    (hPants : HasMarkedTwoCuspPants W)
    (st : ∀ c : Fin D.components, WP.Stable (D.genus c) (D.boundaryCount c))
    (x : PositiveLengths r) (L : PositiveLengths k)
    (rho : ∀ c : Fin D.components, BorderedWP.MarkedRepresentation
      (W.typeData (D.genus c) (D.boundaryCount c) (st c)).referencePeripheral
      (originalMixedPieceLengths D x.val L.val c)) :
    let X : PositiveLengths (r+k) := ⟨mixedChamberCompletionEdgeLengths x.val L.val,
      mixedChamberCompletionEdgeLengths_pos x.val L.val x.property L.property⟩
    ∃ tau : ∀ c : Fin (C).components,
      PieceRepresentation W (C) (completion_piece_stable D st) X.val c,
        ∀ c : Fin D.components,
          Deck (BorderedWP.markedImage (tau (old c))) = Deck (BorderedWP.markedImage (rho c)) := by
  let X : PositiveLengths (r+k) := ⟨mixedChamberCompletionEdgeLengths x.val L.val,
    mixedChamberCompletionEdgeLengths_pos x.val L.val x.property L.property⟩
  let T := completion_piece_stable D st
  have hOld (c : Fin D.components) :
      ∃ tau : PieceRepresentation W (C) T X.val (old c),
        Deck (BorderedWP.markedImage tau) = Deck (BorderedWP.markedImage (rho c)) :=
    retarget_original_mixed_piece W (completion_original_genus D c)
      (completion_original_boundaryCount D c) (st c) (T (old c)) _ _
      (completionOriginalSlots D c) (completion_original_piece_lengths D x.val L.val c) (rho c)
  classical
  choose tauOld hOld using hOld
  have hNew (i : Fin k) : Nonempty (PieceRepresentation W (C) T X.val (added i)) := by
    let e := (completionPantsBoundaryEquiv D i).trans (Fintype.equivFin ((C).Boundary (added i)))
    let P : Fin 3 → ℝ := fun j => if j = 2 then L.val i else 0
    have hP : (C).boundaryLengths X.val (added i) = P ∘ e.symm := by
      funext j
      obtain ⟨b,rfl⟩ := e.surjective j
      rw [Function.comp_apply,e.symm_apply_apply]
      change (C).boundaryLengths (mixedChamberCompletionEdgeLengths x.val L.val) (added i)
        ((Fintype.equivFin ((C).Boundary (added i))) (completionPantsBoundaryEquiv D i b)) =
          if b = 2 then L.val i else 0
      exact completion_pants_boundaryLength D i x.val L.val b
    obtain ⟨p⟩ := hPants (L.val i) (L.property i)
    obtain ⟨q,_⟩ := retarget_original_mixed_piece W (completion_pants_genus D i)
      (completion_pants_boundaryCount D i) (by decide) (T (added i)) P _ e.symm hP p
    exact ⟨q⟩
  let tauPants (i : Fin k) : PieceRepresentation W (C) T X.val (added i) :=
    Classical.choice (hNew i)
  let tau : ∀ c : Fin (C).components, PieceRepresentation W (C) T X.val c :=
    Fin.addCases tauOld tauPants
  refine ⟨tau,fun c => ?_⟩
  have ht : tau (old c) = tauOld c := Fin.addCases_left _
  rw [ht]
  exact hOld c

include J in
/-- Supply the actual marked pieces of the cofinite completion, using
the original literal marked images on every original vertex. -/
theorem exists_mixed_completion_marked_pieces
    (st : ∀ c : Fin D.components, WP.Stable (D.genus c) (D.boundaryCount c))
    (x : PositiveLengths r) (L : PositiveLengths k)
    (rho : ∀ c : Fin D.components, BorderedWP.MarkedRepresentation
      (W.typeData (D.genus c) (D.boundaryCount c) (st c)).referencePeripheral
      (originalMixedPieceLengths D x.val L.val c)) :
    let X : PositiveLengths (r+k) := ⟨mixedChamberCompletionEdgeLengths x.val L.val,
      mixedChamberCompletionEdgeLengths_pos x.val L.val x.property L.property⟩
    ∃ tau : ∀ c : Fin (C).components,
      PieceRepresentation W (C) (completion_piece_stable D st) X.val c,
        ∀ c : Fin D.components,
          Deck (BorderedWP.markedImage (tau (old c))) = Deck (BorderedWP.markedImage (rho c)) :=
  exists_mixed_completion_marked_pieces_of_two_cusp_pants D W
    (hasMarkedTwoCuspPants_of_classicalBorderedSlices W J) st x L rho

#print axioms exists_mixed_completion_marked_pieces

end WP.V5.BoundaryRelabelProposal
