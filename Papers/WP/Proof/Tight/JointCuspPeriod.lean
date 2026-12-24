import Papers.WP.Proof.Tight.JointCuspPlane
import Papers.WP.Proof.Tight.JointCuspHalf
import Papers.WP.Proof.Tight.JointCuspLast

/-! Actual logarithmic coordinates, with exactly the two distinguished nonzero periods. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspPeriod
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier
open scoped unitInterval
open CuspOrient CuspStraight CuspAtlas CuspPassage CuspSecant
open WP.V5.Local.Statements CuspPartition CuspInner
open CuspLens
open CuspCylinder CuspPlane CuspHalf WP.V5.CutComponentFamily

variable {p k n : ℕ} {R S : CofiniteSurfaceGroup}

theorem exact_ends (Q : PeripheralSystem S.val (n + 1)) (D : ReferencePants S Q 0)
    (N : Subgroup (Deck S.val)) [N.Normal] (i : Fin (n + 1)) (u : Fin n)
    (hi : i ≠ Fin.last n) (h : Q.generator i ∉ N)
    (h₀ : ∀ j : Fin n, j ≠ u → Q.generator j.castSucc ∈ N) :
    ∀ j, Q.generator j ∈ N ↔ j ≠ i ∧ j ≠ Fin.last n := by
  have h₁ (j : Fin (n + 1)) (hj : j ≠ u.castSucc) (hL : j ≠ Fin.last n) :
      Q.generator j ∈ N := by
    obtain ⟨a, rfl⟩ := Fin.eq_castSucc_of_ne_last hL
    exact h₀ a (fun e => hj (congrArg Fin.castSucc e))
  have hui : i = u.castSucc := by
    by_contra hne
    exact h (h₁ i hne hi)
  have hlast : Q.generator (Fin.last n) ∉ N := by
    intro hL
    apply h
    apply CuspLast.final_end Q D N i
    intro j hj
    by_cases h' : j = Fin.last n
    · exact h' ▸ hL
    exact h₁ j (hui ▸ hj) h'
  intro j
  refine ⟨fun hj => ⟨fun he => h (he ▸ hj), fun he => hlast (he ▸ hj)⟩, fun hj => ?_⟩
  exact h₁ j (hui ▸ hj.1) hj.2

variable {P : PeripheralSystem R.val (p + (k + 1))} (L : Fin p → ℝ)
  (ρ : MarkedRepresentation P (Fin.append L (fun _ : Fin (k + 1) => 0)))
  (ι : Deck S.val →* Deck R.val) (m : ℕ)
local notation "G" => markedImage ρ
local notation "e₀" => markedReferenceDeckEquiv ρ
local notation "map₀" => (e₀).toMonoidHom.comp ι

variable (b : ActualSimpleOriginalCurve (markedImage ρ))
  (c : Vertex (markedImage ρ) (CuspGuard.singleton b.val))
local notation "A" => CuspGuard.singleton b.val
local notation "C₀" => CutTree.componentRegion (G) (A) c

lemma chart (h : ∃ W : ℍ ≃ₜ ℍ, ∀ (d : Deck S.val) (z : ℍ),
    W ((d : PSL2) • z) = (ι d : PSL2) • W z) : ∃ W : ℍ ≃ₜ ℍ, Chart (map₀) W := by
  obtain ⟨W, hW⟩ := h
  obtain ⟨V, _, hV⟩ := ρ.property.marking
  refine ⟨W.trans V, fun d z => ?_⟩
  change V (W ((d : PSL2) • z)) = _
  rw [hW]
  exact hV _ _

lemma nonzero (H : C(ℍ, ℂ)) (h : Coordinates b c H) (v : Deck S.val)
    (hv : ι v = (e₀).symm b.val.deck ∨ ι v = ((e₀).symm b.val.deck)⁻¹) :
    v ∉ CuspCylinder.zero L ρ ι H := by
  have h₀ (w : Deck S.val) (hw : ι w = (e₀).symm b.val.deck)
      (hn : w ∈ CuspCylinder.zero L ρ ι H) : False := by
    have he : (map₀) w = b.val.deck := by
      change (e₀) (ι w) = _
      rw [hw, MulEquiv.apply_symm_apply]
    let z := UpperHalfPlane.I
    have h' : H ((b.val.deck : PSL2) • z) = H z := by
      rw [← he]
      exact hn z
    have hp := h.2.2.2.1 z
    rw [h'] at hp
    exact (Complex.ofReal_ne_zero.mpr b.val.period_pos.ne')
      (add_left_cancel (hp.symm.trans (add_zero _).symm))
  intro hn
  rcases hv with hv|hv
  · exact h₀ v hv hn
  exact h₀ v⁻¹ (by rw [map_inv, hv, inv_inv]) ((CuspCylinder.zero L ρ ι H).inv_mem hn)

set_option maxHeartbeats 1400000 in
-- The endpoint at infinity is kept separate while developing the remaining punctures.
theorem finite (Q : PeripheralSystem S.val (n + 1)) (D : ReferencePants S Q 0)
    (i : Fin (n + 1)) (h : Annular L ρ Q i (Fin.last n) m ι b c)
    (hc : range b.val.axis ⊆ frontier (C₀)) (hN : Nontrivial (DownstairsVertex (G) (A))) :
    ∃ H : C(ℍ, ℂ), Coordinates b c H ∧ Vanishing L ρ m b c H := by
  let l := classicalLift (Deck S.val) S.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck S.val) S.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck S.val) S.val.property.2
  obtain ⟨W, hW⟩ := chart L ρ ι h.2.1
  have hb : ∃ d, (map₀) d = b.val.deck := by
    rcases h.2.2.2.1 with he|he
    · refine ⟨Q.generator i, ?_⟩
      change (e₀) (ι _) = _
      rw [he, MulEquiv.apply_symm_apply]
    refine ⟨(Q.generator i)⁻¹, ?_⟩
    change (e₀) (ι _) = _
    rw [map_inv, he, inv_inv, MulEquiv.apply_symm_apply]
  obtain ⟨F, u, hround, hn, hf, hfree⟩ := CuspPlane.chart b Q (map₀) W l D hW hb
  have hF : Fibres b c F := by
    intro z w
    rw [hf]
    constructor
    · rintro ⟨d, hd⟩
      exact ⟨(map₀) d, hd, (h.2.2.1 (ι d)).mpr ⟨d, rfl⟩⟩
    rintro ⟨d, hd, hfix⟩
    obtain ⟨v, rfl⟩ := (e₀).surjective d
    obtain ⟨a, rfl⟩ := (h.2.2.1 v).mp hfix
    exact ⟨a, hd⟩
  have hDeck (z : ℍ) : F ((b.val.deck : PSL2) • z) = F z := by
    obtain ⟨d, hd⟩ := hb
    exact ((hf z _).mpr ⟨d, by rw [hd]⟩).symm
  obtain ⟨H, hH⟩ := CuspLog.logarithm b F hround hn hDeck
  obtain ⟨K, hK, hk⟩ := CuspHalf.orient b c F H hN hc hF hH
  have hshift (d : Deck S.val) : ∃ r : ℝ, ∀ z, K (((map₀) d : PSL2) • z) = K z + r :=
    hK.2.2.2.1 _ (fun z => ((hf z _).mpr ⟨d, rfl⟩).symm)
  have hA (d : Deck S.val) : ∃ r : ℂ, ∀ z, K (ρ.val.hom (ι d) • z) = K z + r := by
    obtain ⟨r, hr⟩ := hshift d
    exact ⟨r, hr⟩
  let N := CuspCylinder.zero L ρ ι K
  let _ : N.Normal := CuspCylinder.normal L ρ ι K hA
  refine ⟨K, hk, vanishing L ρ Q i (Fin.last n) m ι D b c h K hA ?_⟩
  apply exact_ends Q D N i u h.1 (nonzero L ρ ι b c K hk _ h.2.2.2.1)
  intro j hj
  obtain ⟨G₁, g, hG, hg, hh⟩ := hfree j hj
  have he := hK.2.2.2.2 G₁ g hg hh
  obtain ⟨r, hr⟩ := hshift (Q.generator j.castSucc)
  rw [hG, hr] at he
  have h₀ : (r : ℂ) = 0 := add_left_cancel (he.symm.trans (add_zero _).symm)
  intro z
  exact (hr z).trans (by rw [h₀, add_zero])

theorem all (Q : PeripheralSystem S.val n) (D : ReferencePants S Q 0)
    (i j : Fin n) (h : Annular L ρ Q i j m ι b c)
    (hc : range b.val.axis ⊆ frontier (C₀)) (hN : Nontrivial (DownstairsVertex (G) (A))) :
    ∃ H : C(ℍ, ℂ), Coordinates b c H ∧ Vanishing L ρ m b c H := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := Equiv.swap (Fin.last n) j
    have he : e (Fin.last n) = j := Equiv.swap_apply_left _ _
    have hi : e (e.symm i) = i := e.apply_symm_apply _
    refine finite L ρ ι m b c (CuspMask.rename Q e) (reindexReferencePants Q e D)
      (e.symm i) ?_ hc hN
    refine ⟨fun h' => h.1 (hi.symm.trans ((congrArg e h').trans he)), h.2.1, h.2.2.1, ?_, ?_⟩
    · change ι (Q.generator (e (e.symm i))) = _ ∨ ι (Q.generator (e (e.symm i))) = _
      rw [hi]
      exact h.2.2.2.1
    intro u hu hu'
    exact h.2.2.2.2 (e u) (fun h' => hu (e.eq_symm_apply.mpr h'))
      (fun h' => hu' (e.injective (h'.trans he.symm)))

end WP.V5.GenuineChildCut.CuspPeriod
end
