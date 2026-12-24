import Papers.WP.Proof.Tight.JointCuspOuter

/-! The only possible obstruction to reassembly is a transverse pair of
shortest simple axes with no strictly improving corner exchange. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspChallenge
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

open CuspInner CuspDescent CuspParent CuspPartition WP.V5.CutComponentFamily
open CuspCarry PantsHolonomy

variable {p k : ℕ} {R : CofiniteSurfaceGroup} {S : Fin 2 → CofiniteSurfaceGroup}
  {P : PeripheralSystem R.val (p + (k + 1))}
  (L : Fin p → ℝ) (g : ℕ) (i : Fin p) (J : Finset (Fin k))
  (Q : ∀ c, PeripheralSystem (S c).val ((cut g i J).boundaryCount c))
  (j : ∀ c, Deck (S c).val →* Deck R.val)
  (u : Fin 1 → PSLAxis R.val)

local notation "D" => cut g i J
local notation "A₀" => Fin.append L (fun _ : Fin (k + 1) => (0 : ℝ))
local notation "a₀" r:max => Fin.castAdd (k + 1) r
local notation "b₀" r:max => Fin.natAdd p (Fin.succ r)
local notation "L₀" => inner g i J
local notation "L₁" => outer g i J

def Cross (a : PSLAxis R.val) (y : ActualSimpleOriginalCurve R.val) : Prop :=
  ¬ pslConjugateOrInverse y.val.deck a.deck ∧
    ¬ Disjoint (pslAxisTrace R.val a) (pslAxisTrace R.val y.val)

def LocalMinimum (ρ : MarkedRepresentation P (A₀)) (a : PSLAxis R.val) (t : ℝ) : Prop :=
  ∀ y, Violation L i t ρ y → Cross a y

theorem transverse (hs : Stable g p) (E : ReferencePants R P g)
    (h₀ : CuspTag.Side P u (D) 0 (Q 0) (j 0)) (hw : Wall i P (u 0))
    (h₁ : CuspTag.Side P u (D) 1 (Q 1) (j 1)) (T : ReferencePants (S 0) (Q 0) 0)
    (T' : ReferencePants (S 1) (Q 1) g) (he : Ready u (D) S Q j)
    (x : PositiveLengths 1) (ρ : MarkedRepresentation P (A₀))
    (ht : x.val 0 = physicalLength (ρ.val.hom (u 0).deck))
    (τ : ∀ c, MarkedRepresentation (Q c) (CuspKernel.lengths g i J L x c))
    (hτ : ∀ c, (τ c).val = restrictMarkedHolonomy (j c) ρ.val)
    (hi : Tight (L₀) (τ 0)) (ho : Tight (L₁) (τ 1)) :
    LocalMinimum L i ρ (u 0) (x.val 0) := by
  intro y hy
  refine ⟨fun hh => CuspInner.seam L i hs E _ hw _ ρ ht y hh hy, ?_⟩
  intro hd
  obtain ⟨c, v, hv⟩ := he.1 y (fun d => by rw [Subsingleton.elim d 0]; exact hd)
  fin_cases c
  · exact CuspInner.inside L i J x u (j 0) hs E hw (Q 0) T h₀ ρ (τ 0) (hτ 0) hi y v hv hy
  exact CuspOuter.outside L g i J Q j u hs E h₀ hw h₁ T T' he.2 x ρ (τ 1) (hτ 1)
    ho y v hv hy

section Short
variable (ρ : MarkedRepresentation P (Fin.append L (fun _ : Fin (k + 1) => 0)))
  (a : PSLAxis R.val) (t : ℝ)
local notation "ℓ" c:max => cycleLength (toMarkedClass ρ) c

def Away (b : Cycle P) : Prop :=
  (∃ r, boundary P r = b) ∨ ∃ v : ActualSimpleOriginalCurve R.val, cycle P v = b ∧
    Disjoint (pslAxisTrace R.val a) (pslAxisTrace R.val v.val)

def Exchange (m : ℕ) (y : ActualSimpleOriginalCurve R.val) : Prop :=
  ∃ b z : Cycle P, Away a b ∧
    CuspDefect.projection P p b.val = word P p a.deck ∧
    CuspDefect.projection P m z.val = word P m y.val.deck ∧
    ℓ b + ℓ z < t + len ρ y

lemma boundary_value (hs : Stable g p) (E : ReferencePants R P g)
    (r : Fin p) (b : Cycle P) (hb : ∃ w, boundary P w = b)
    (he : CuspDefect.projection P p b.val = word P p (P.generator (a₀ r))) :
    ℓ b = L r := by
  obtain ⟨w, rfl⟩ := hb
  have hh := (projection_eq_capped (p := p) (k := k + 1) P
    (boundary P w).val (boundary P (a₀ r)).val).mp he
  have h := distinct_protected P (actualWPPeripheral g p hs) E (actualWPPants g p hs) r w hh
  rw [h, boundary_length, Fin.append_left]

lemma away_cost (hs : Stable g p) (E : ReferencePants R P g)
    (hw : Wall i P a) (ht : t ≤ L i) (hl : LocalMinimum L i ρ a t)
    (b : Cycle P) (hb : Away a b)
    (he : CuspDefect.projection P p b.val = word P p a.deck) :
    t ≤ ℓ b := by
  have hi := he.trans hw.1
  rcases hb with hb | ⟨v, rfl, hd⟩
  · exact ht.trans_eq (boundary_value L g ρ hs E i b hb hi).symm
  rw [length_eq]
  by_contra! hy
  exact (hl v (Or.inl ⟨i, hi, hy.le.trans ht, Or.inr hy⟩)).2 hd

def Counter (m : ℕ) (r : Fin p) (y : ActualSimpleOriginalCurve R.val) : Prop :=
  (m = p ∧ (r ≠ i ∨ len ρ y < t) ∨ m = p + 1 ∧ r = i) ∧
    word P m y.val.deck = word P m (P.generator (a₀ r)) ∧ len ρ y ≤ L r

lemma shorter (m : ℕ) (r : Fin p) (y : ActualSimpleOriginalCurve R.val)
    (hc : Counter L i ρ t m r y) (v : ActualSimpleOriginalCurve R.val)
    (he : word P m v.val.deck = word P m y.val.deck) (ht : len ρ v < len ρ y) :
    Violation L i t ρ v := by
  obtain ⟨⟨rfl, hh⟩ | ⟨rfl, rfl⟩, hw, hl⟩ := hc
  · exact Or.inl ⟨r, he.trans hw, ht.le.trans hl, hh.imp_right ht.trans⟩
  exact Or.inr ⟨he.trans hw, ht.le.trans hl⟩

def First (y : ActualSimpleOriginalCurve R.val) : Prop :=
  ∀ v, Violation L i t ρ v → len ρ y ≤ len ρ v

theorem no_exchange (hs : Stable g p) (E : ReferencePants R P g)
    (hw : Wall i P a) (ht : t ≤ L i) (hl : LocalMinimum L i ρ a t)
    (m : ℕ) (r : Fin p) (y : ActualSimpleOriginalCurve R.val)
    (hc : Counter L i ρ t m r y) (hf : First L i ρ t y) :
    ¬ Exchange L ρ a t m y := by
  rintro ⟨b, z, hb, he, hz, hlt⟩
  have h₀ := away_cost L g i ρ a t hs E hw ht hl b hb he
  have h₁ : ℓ z < len ρ y := by linarith
  by_cases h : ∃ w, boundary P w = z
  · have hm : p ≤ m := by rcases hc.1 with h|h <;> omega
    have hp := projection_mono P hm (a := z.val) (b := (boundary P (a₀ r)).val)
      (hz.trans hc.2.1)
    rw [boundary_value L g ρ hs E r z h hp] at h₁
    exact (not_lt.mpr hc.2.2) h₁
  obtain ⟨v, rfl⟩ := represent z h
  rw [length_eq] at h₁
  exact (not_lt.mpr (hf v (shorter L i ρ t m r y hc v hz h₁))) h₁

theorem obstruction (hs : Stable g p) (E : ReferencePants R P g)
    (hw : Wall i P a) (ht : t ≤ L i) (hl : LocalMinimum L i ρ a t)
    (h : ¬ Minimum L t ρ) :
    ∃ (m : ℕ) (r : Fin p) (y : ActualSimpleOriginalCurve R.val),
      Cross a y ∧ Counter L i ρ t m r y ∧ First L i ρ t y ∧ ¬ Exchange L ρ a t m y := by
  obtain ⟨y, hy, hf⟩ := critical L t ρ hs E h i
  have h₀ : ∃ m r, Counter L i ρ t m r y := by
    rcases hy with ⟨r, hr, hr', h⟩ | ⟨hr, hr'⟩
    · exact ⟨p, r, Or.inl ⟨rfl, h⟩, hr, hr'⟩
    exact ⟨p + 1, i, Or.inr ⟨rfl, rfl⟩, hr, hr'⟩
  obtain ⟨m, r, hmr⟩ := h₀
  exact ⟨m, r, y, hl y hy, hmr, hf, no_exchange L g i ρ a t hs E hw ht hl m r y hmr hf⟩

end Short
end WP.V5.GenuineChildCut.CuspChallenge
end
