import Papers.WP.Proof.Local.TightShortSimple

/-! The length spectrum of all surviving words is locally finite, including powers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightMinimum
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
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift ConvexDomain
open WP.V5.Local.WordMinimum
open Protected WP.V5.Local.BorderedWP

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

open TightWords CuspShore PrunedWeights CuspAxisTest

theorem positive_base (q : MarkedClass P L) (a : Deck R.val) (m : ℕ) (hm : 0 < m)
    (h : 0 < TightWords.length q (referenceUnorientedWord (a ^ m))) :
    0 < TightWords.length q (referenceUnorientedWord a) := by
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep q
  have he : toMarkedClass ρ = q := hρ
  rw [← he, TightWords.physical, map_pow] at h
  rw [← he, TightWords.physical]
  let d := ρ.val.hom a
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  apply lt_of_lt_of_le (div_pos h hm')
  apply le_csInf (range_nonempty _)
  rintro _ ⟨z,rfl⟩
  rw [div_le_iff₀ hm', mul_comm]
  have hh (k : ℕ) : dist z (d ^ k • z) ≤ k * dist z (d • z) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul]
      have ht := dist_triangle z (d • z) (d • d ^ k • z)
      rw [(isometry_smul ℍ d).dist_eq] at ht
      push_cast
      linarith
  exact (physical_lower _ z).trans (hh m)

theorem positive_spectrum (q : MarkedClass P L) (b : ℝ) :
    {x | ∃ w, 0 < TightWords.length q w ∧ TightWords.length q w = x ∧ x ≤ b}.Finite := by
  classical
  let D := {a : Curves q // Primitive a.val}
  let l (c : D) := TightWords.length q c.val.val
  have hf : {c : D | l c ≤ b}.Finite := TightWords.finite q b
  let A (c : D) := (fun m : ℕ => m * l c) '' Set.Iic ⌊b / l c⌋₊
  have ha (c : D) : (A c).Finite := (finite_Iic _).image _
  apply (hf.biUnion (fun c _ => ha c)).subset
  rintro x ⟨w, hw, rfl, hb⟩
  obtain ⟨d,hd⟩ := Quot.exists_rep w
  have h : referenceUnorientedWord d = w := hd
  rw [← h] at hw hb ⊢
  have hn : (d : PSL2) ≠ 1 := by
    intro he
    rw [show d = 1 from Subtype.ext he] at hw
    obtain ⟨ρ,hρ⟩ := Quot.exists_rep q
    have hq : toMarkedClass ρ = q := hρ
    rw [← hq, TightWords.physical, map_one] at hw
    exact hw.not_ge ((physical_lower _ UpperHalfPlane.I).trans_eq (by simp))
  obtain ⟨a, ha, m, hm, he, _⟩ := BallBorel.exists_primitive_power_with_displacement
    (Deck R.val) R.val.property.2 d d.property hn
  let y : Deck R.val := ⟨a,ha.1⟩
  have hy : y ^ m = d := Subtype.ext he
  have hs := positive_base q y m hm (by rw [hy]; exact hw)
  have hp : IsPrimitiveDeck R.val y :=
    ⟨fun e => ha.2.1 (congrArg Subtype.val e), fun u k hk e =>
      ha.2.2 u u.property k hk (congrArg Subtype.val e)⟩
  let c : D := ⟨⟨referenceUnorientedWord y, hs⟩, y,rfl,hp⟩
  have hc : l c ≤ b := (power_shorter q y m hm).trans (by rw [hy]; exact hb)
  have heq : TightWords.length q (referenceUnorientedWord d) = (m : ℝ) * l c := by
    rw [← hy]
    exact power_length q y (hs) hm
  have hpos : 0 < l c := hs
  rw [heq] at hb
  exact mem_iUnion₂.mpr
    ⟨c,hc,m,Nat.le_floor ((le_div_iff₀ hpos).mpr hb),heq.symm⟩

end WP.V5.GenuineChildCut.TightMinimum
