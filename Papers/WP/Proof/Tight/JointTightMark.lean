import Papers.WP.Proof.Tight.JointTightParent

/-! Strict minima of capped simple classes are transported
to unit mass on the associated ordered stabilizer cosets. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightMark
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
open Protected CuspDefect

open WP.V5.Local.Statements PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest


open WP.Critical WP.Critical.CutGraphData TightChildPieces
variable {n k : ℕ} {R S : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}

def code (c : Cycle P) : ReferenceWordClass R.val :=
  Quot.lift referenceWordClass (fun _ _ h => Quotient.sound h) c.val

theorem injective : Injective (code (P := P)) := by
  intro a b h
  obtain ⟨v, hv⟩ := Quot.exists_rep a.val
  obtain ⟨w, hw⟩ := Quot.exists_rep b.val
  unfold code at h
  rw [← hv, ← hw] at h
  apply Subtype.ext
  rw [← hv, ← hw]
  exact Quot.sound ((referenceWordClass_eq_iff _ _).mp h)

def Minima (q : MarkedClass P (fun _ => 0)) (L : ℝ) (γ : Fin k → Cycle P) : Prop :=
  ∀ i, cycleLength q (γ i) ≤ L ∧
    ∀ c : Cycle P, (¬ ∃ j, boundary P j = c) → c ≠ γ i →
      CuspDefect.projection P 0 c.val = CuspDefect.projection P 0 (γ i).val →
      cycleLength q (γ i) < cycleLength q c

variable {g : ℕ} {E : ReferencePants R P g}
    (C : MeasurablePhysicalFNCoordinates E (fun _ => 0))
    (j : Fin k ↪ Fin (pantsDimension g n))
    {M : GeometricMarkingGroup P} (B : InversePrecompositionAction P (fun _ => 0) M)

local notation "K" => MappingClass P M
local notation "v" => fun i => referenceWordClass (E.axis (j i)).deck
local notation "H" => referenceOrderedTupleStabilizer M (fun i => (E.axis (j i)).deck)
local notation "X" => MarkedClass P (fun _ => 0)

lemma unit (a : PeripheralRelabelling P 1)
    (ρ : MarkedRepresentation P (fun _ => 0)) (L : ℝ) (γ : Fin k → Cycle P)
    (hw : Minima (toMarkedClass ρ) L γ)
    (he : ∀ i, referenceWordClass (a.deck (E.axis (j i)).deck) = code (γ i)) :
    TightParent.weight C j L (toMarkedClass (a.move P _ ρ)) = 1 := by
  let b (i : Fin k) := cycle P ⟨E.axis (j i), E.simple (j i)⟩
  have hb (i) : CuspTransfer.move a (b i) = γ i := injective (he i)
  let q := toMarkedClass (a.move P (fun _ => 0) ρ)
  have hlen (i) : TightParent.radii C j q i = cycleLength (toMarkedClass ρ) (γ i) := by
    rw [← hb, ← CuspTransfer.length, TightParent.radii]
    dsimp only [q, b]
    rw [C.actualLength, CuspAxisTest.length_eq]
    rfl
  have hcut : TightParent.radii C j q ∈ cutLengthBox k L :=
    ⟨fun i => ((C.chart q).property (j i)).le, fun i => (hlen i).trans_le (hw i).1⟩
  have hwin : TightParent.Wins P (E.axis ∘ j) (TightParent.radii C j q) q := by
    intro i c hc hn hp
    rw [hlen]
    unfold q
    rw [CuspTransfer.length]
    refine (hw i).2 _ (CuspTransfer.interior a c hc) ?_ ?_
    · intro eq
      rw [← hb i] at eq
      have h' := congrArg (CuspTransfer.move (a.symm P)) eq
      rw [CuspTransfer.back, CuspTransfer.back] at h'
      exact hn (congrArg Subtype.val h')
    · rw [← hb i]
      exact (CuspMask.cap a (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) 0 c (b i)).mp hp
  rw [TightParent.weight, indicator_of_mem hwin, cutLengthTest, indicator_of_mem hcut]

include B in
theorem one (q : X) (L : ℝ) (γ : Fin k → Cycle P)
    (hw : Minima q L γ) (c : K ⧸ H) (he : c.out • (v) = code ∘ γ) :
    TightParent.weight C j L (BorderedWP.move P _ B c.out⁻¹ q) = 1 := by
  let _ := M.inner_normal
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective c.out
  have hm : mappingClassOf P M f = c.out := hf
  have ha := (M.geometric_mem f.val).mp f.property
  obtain ⟨F, hF, hE⟩ := ha.2
  let a : PeripheralRelabelling P 1 :=
    { deck := f.val
      peripheral := fun i => by
        obtain ⟨b, hb⟩ := ha.1 i
        exact ⟨b, Or.inl hb⟩
      lift := F
      lift_isotopy := hF
      lift_equivariant := hE }
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep q
  have hx : toMarkedClass ρ = q := hρ
  rw [← hx] at hw
  rw [← hx, ← hm, ← map_inv, BorderedWP.move, B.on_representatives]
  rw [← hm] at he
  exact unit C j a ρ L γ hw (fun i => congrFun he i)

theorem coset (γ : Fin k → Cycle P) (h : code ∘ γ ∈ MulAction.orbit K (v)) :
    ∃ c : K ⧸ H, c.out • (v) = code ∘ γ := by
  obtain ⟨a, ha⟩ := h
  let c : K ⧸ H := QuotientGroup.mk a
  refine ⟨c, ?_⟩
  have hc : c.out⁻¹ * a ∈ H := QuotientGroup.eq.mp (Quotient.out_eq c)
  change (c.out⁻¹ * a) • (v) = (v) at hc
  rw [mul_smul, inv_smul_eq_iff] at hc
  exact hc.symm.trans ha

lemma shift {G U : Type*} [Group G] [MulAction G U] (D : Subgroup G)
    (t : U → ℝ≥0∞) (hi : ∀ d : D, ∀ y : U, t (d.val • y) = t y) (a : G) (q : U) :
    (∑' c : G ⧸ D, t (c.out⁻¹ • (a • q))) = ∑' c : G ⧸ D, t (c.out⁻¹ • q) := by
  rw [← (MulAction.toPerm a : Equiv.Perm (G ⧸ D)).tsum_eq
    (fun c : G ⧸ D => t (c.out⁻¹ • (a • q)))]
  refine tsum_congr fun c => ?_
  let d := a • c
  have hd : QuotientGroup.mk (s := D) (a * c.out) = d :=
    congrArg (fun x : G ⧸ D => a • x) (Quotient.out_eq c)
  have he : d.out⁻¹ * (a * c.out) ∈ D := QuotientGroup.eq.mp
    ((Quotient.out_eq d).trans hd.symm)
  have hx := hi ⟨_, he⟩ (c.out⁻¹ • q)
  simp only [mul_smul, smul_inv_smul] at hx
  exact hx

end WP.V5.GenuineChildCut.TightMark
end
