import Papers.WP.Proof.Local.TightParityPair
/-! Parity extends across each gluing of a connected cut. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut.TightParity

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

open WP.V5.Local.CuspLabels


open WP.V5.Stage1.CoherentLift WP.V5.Local.BasedCarrier

open MulAction

variable {n k : ℕ} {Δ : SurfaceGroup}

def Dual (P : PeripheralSystem Δ n) (u : Fin k → PSLAxis Δ) : Prop :=
  ∀ i : Fin k, ∃ F : Deck Δ →* Values, (∀ s, F (P.generator s) = 1) ∧
    ∀ j, F (u j).deck = tag i j

theorem same (F : Deck Δ →* Values) {x y : Deck Δ}
    (h : pslConjugateOrInverse x y) {v : Values} (hv : v⁻¹ = v) (hx : F x = v) :
    F y = v := by
  obtain ⟨d,h|h⟩ := h
  · rw [h, map_mul, map_mul, map_inv, hx, mul_comm (F d), mul_assoc, mul_inv_cancel, mul_one]
  rw [h, map_mul, map_mul, map_inv, map_inv, hx, hv, mul_comm (F d), mul_assoc,
    mul_inv_cancel, mul_one]

theorem aligned (P : PeripheralSystem Δ n) (u v : Fin k → PSLAxis Δ)
    (he : ∀ i, pslConjugateOrInverse (v i).deck (u i).deck) (h : Dual P u) : Dual P v := by
  intro i
  obtain ⟨F,hp,hu⟩ := h i
  exact ⟨F,hp,fun j =>
    same F (pslConjugateOrInverse_equivalence.symm (he j)) (tag_inv i j) (hu j)⟩

section Data
variable (P : PeripheralSystem Δ n) (u : Fin k → PSLAxis Δ) (D : MulticurveCutData n k)
  (S : Fin D.components → CofiniteSurfaceGroup)
  (Q : ∀ c, PeripheralSystem (S c).val (D.boundaryCount c))
  (j : ∀ c, Deck (S c).val →* Deck Δ)
  (B : Fin D.components → Vertex Δ u)
  (ho : ∀ v : Vertex Δ u, ∃ c, ∃ d : Deck Δ, v = d • B c)
  (hu : ∀ i j (d : Deck Δ), d • B i = B j → i = j)

include ho hu in
theorem glue (hs : IsSimpleCut Δ u)
    (J : ∀ c, Deck (S c).val ≃* stabilizer (Deck Δ) (B c))
    (hj : ∀ c x, (J c x).val = j c x)
    (hD : D.components ≤ 1) (ht : ∀ c, CuspTag.Side P u D c (Q c) (j c))
    (hp : ∀ c i (d : Deck Δ) (x : Deck (S c).val),
      j c x = d * (u i).deck * d⁻¹ →
      ∃ s : {a : Fin k × Fin 2 // D.edgeVertex a = c}, s.val.1 = i ∧
        pslConjugateOrInverse x ((Q c).generator (Fintype.equivFin (D.Boundary c) (.inr s)))) :
    Dual P u := by
  intro r
  choose φ hφ hψ using fun c => local_pair (R := S c) D hD c (Q c) r
  let f := fun c => (φ c).comp (J c).symm.toMonoidHom
  have he (c) (i : Fin k) (d : Deck Δ)
      (hd : (d * (u i).deck * d⁻¹) • B c = B c) :
      IsConj (f c ⟨d * (u i).deck * d⁻¹, hd⟩) (tag r i) := by
    let b : stabilizer (Deck Δ) (B c) := ⟨d * (u i).deck * d⁻¹, hd⟩
    have hb := (hj c ((J c).symm b)).symm.trans (congrArg Subtype.val ((J c).apply_symm_apply b))
    obtain ⟨s, hi, h⟩ := hp c i d _ hb
    have h₀ := hψ c s
    rw [hi] at h₀
    exact isConj_iff_eq.mpr (same (φ c) (pslConjugateOrInverse_equivalence.symm h)
      (tag_inv r i) h₀)
  obtain ⟨F, hF⟩ := CuspAssemble.cut Δ u hs B ho hu (tag r) f he
  have ha (c) (x : Deck (S c).val) : F (j c x) = φ c x := by
    have hc : IsConj (F (J c x).val) (φ c ((J c).symm (J c x))) := hF c (J c x)
    rw [(J c).symm_apply_apply, hj] at hc
    exact isConj_iff_eq.mp hc
  refine ⟨F,fun s => ?_,fun i => ?_⟩
  · let c := D.cuspVertex s
    have h := (ht c).1 ⟨s,rfl⟩
    exact same F (pslConjugateOrInverse_equivalence.symm h) inv_one
      ((ha c _).trans (hφ c ⟨s,rfl⟩))
  let c := D.edgeVertex (i,0)
  have h := (ht c).2.1 ⟨(i,0),rfl⟩
  exact same F (pslConjugateOrInverse_equivalence.symm h) (tag_inv r i)
    ((ha c _).trans (hψ c ⟨(i,0),rfl⟩))

end Data
end WP.V5.GenuineChildCut.TightParity
end
