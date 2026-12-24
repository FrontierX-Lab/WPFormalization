import Papers.WP.Proof.AlgebraicGeometry.StableMarkedPseudofunctorDescentProjections
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.Descent.Precoverage

/-! Morphisms of actual stable marked families satisfy descent for all
fppf covering families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe w

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S X : Scheme.{0}} {g n : ℕ}

private abbrev M := stableMarkedFamilyPseudofunctor

private theorem fppfCover_effectiveEpiFamily (C : S.Cover.{w} Scheme.fppfPrecoverage) :
    EffectiveEpiFamily C.X C.f :=
  (Sieve.effectiveEpimorphic_family _ _).mp <|
    (Presieve.EffectiveEpimorphic.iff_forall_isSheafFor_yoneda _).mpr fun Y =>
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
        (J := Scheme.fppfTopology) (yoneda.obj Y)).isSheafFor _
        (Precoverage.generate_mem_toGrothendieck C.mem₀)

private theorem fppfCover_total_effectiveEpiFamily (C : S.Cover.{w} Scheme.fppfPrecoverage)
    (p : X ⟶ S) :
    EffectiveEpiFamily (fun i => pullback p (C.f i)) (fun i => pullback.fst p (C.f i)) :=
  fppfCover_effectiveEpiFamily (C.pullback₁ p)

private theorem totalProjection_compatible {ι : Type w} {B : ι → Scheme.{0}}
    (f : ∀ i, B i ⟶ S) (F G : StableMarkedCurveFamily S g n)
    (m : ((M g n).toDescentData f).obj F ⟶ ((M g n).toDescentData f).obj G)
    {V : Scheme.{0}} (i j : ι)
    (u : V ⟶ pullback F.prestable.projection (f i))
    (v : V ⟶ pullback F.prestable.projection (f j))
    (h : u ≫ pullback.fst F.prestable.projection (f i) =
      v ≫ pullback.fst F.prestable.projection (f j)) :
    u ≫ (m.hom i).iso.hom ≫ pullback.fst G.prestable.projection (f i) =
      v ≫ (m.hom j).iso.hom ≫ pullback.fst G.prestable.projection (f j) := by
  let p := F.prestable.projection
  let u' := u ≫ pullback.snd p (f i)
  let v' := v ≫ pullback.snd p (f j)
  let q := u' ≫ f i
  have hv : v' ≫ f j = q := by
    calc
      _ = (v ≫ pullback.fst p (f j)) ≫ p := by
        simp only [v', Category.assoc, pullback.condition]
      _ = (u ≫ pullback.fst p (f i)) ≫ p := congrArg (fun t => t ≫ p) h.symm
      _ = q := by simp only [q, u', Category.assoc, pullback.condition]
  let w : V ⟶ pullback p q := pullback.lift (u ≫ pullback.fst p (f i)) (𝟙 V) (by
    simp only [q, u', Category.id_comp, Category.assoc, pullback.condition])
  have hw₁ : w ≫ markedCartesianRestriction p (f i) u' q rfl = u := by
    apply pullback.hom_ext
    · simp only [Category.assoc, markedCartesianRestriction_fst, w, pullback.lift_fst]
    · rw [Category.assoc, markedCartesianRestriction, pullback.lift_snd, ← Category.assoc w]
      exact (congrArg (fun k => k ≫ u') (pullback.lift_snd _ _ _)).trans (Category.id_comp _)
  have hw₂ : w ≫ markedCartesianRestriction p (f j) v' q hv = v := by
    apply pullback.hom_ext
    · simpa only [Category.assoc, markedCartesianRestriction_fst, w, pullback.lift_fst] using h
    · rw [Category.assoc, markedCartesianRestriction, pullback.lift_snd, ← Category.assoc w]
      exact (congrArg (fun k => k ≫ v') (pullback.lift_snd _ _ _)).trans (Category.id_comp _)
  have hc := stableMarkedDescentMap_totalCompatibility f F G m q u' v' rfl hv
  have hw := congrArg (fun t => w ≫ t) hc
  change w ≫ markedCartesianRestriction p (f i) u' q rfl ≫ _ =
    w ≫ markedCartesianRestriction p (f j) v' q hv ≫ _ at hw
  rwa [← Category.assoc w, ← Category.assoc w, hw₁, hw₂] at hw

private def descendTotalHom (C : S.Cover.{w} Scheme.fppfPrecoverage)
    (F G : StableMarkedCurveFamily S g n)
    (m : ((M g n).toDescentData C.f).obj F ⟶ ((M g n).toDescentData C.f).obj G) :
    F.prestable.curve ⟶ G.prestable.curve :=
  letI := fppfCover_total_effectiveEpiFamily C F.prestable.projection
  EffectiveEpiFamily.desc _ (fun i => pullback.fst F.prestable.projection (C.f i))
    (fun i => (m.hom i).iso.hom ≫ pullback.fst G.prestable.projection (C.f i))
    (totalProjection_compatible C.f F G m)

private theorem descendTotalHom_fac (C : S.Cover.{w} Scheme.fppfPrecoverage)
    (F G : StableMarkedCurveFamily S g n)
    (m : ((M g n).toDescentData C.f).obj F ⟶ ((M g n).toDescentData C.f).obj G)
    (i : C.I₀) :
    pullback.fst F.prestable.projection (C.f i) ≫ descendTotalHom C F G m =
      (m.hom i).iso.hom ≫ pullback.fst G.prestable.projection (C.f i) := by
  let := fppfCover_total_effectiveEpiFamily C F.prestable.projection
  exact EffectiveEpiFamily.fac (fun j => pullback F.prestable.projection (C.f j))
    (fun j => pullback.fst F.prestable.projection (C.f j)) _
    (totalProjection_compatible C.f F G m) i

set_option maxHeartbeats 1200000 in
/-- The Mathlib descent-data functor for a genuine fppf cover of schemes is
fully faithful on the original groupoid of stable marked curves. -/
def stableMarkedFppfToDescentDataFullyFaithful (C : S.Cover.{w} Scheme.fppfPrecoverage) :
    ((M g n).toDescentData C.f).FullyFaithful := by
  let Ff := (M g n).toDescentData C.f
  have faith {F G : StableMarkedCurveFamily S g n} (a b : F ⟶ G)
      (h : Ff.map a = Ff.map b) : a = b := by
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    let := fppfCover_total_effectiveEpiFamily C F.prestable.projection
    apply EffectiveEpiFamily.hom_ext _ (fun i => pullback.fst F.prestable.projection (C.f i))
    intro i
    have hi := congrArg (fun m => (m.hom i).iso.hom ≫
      pullback.fst G.prestable.projection (C.f i)) h
    exact (MarkedFamilyIso.cartesian_hom_fst a (C.f i) _ _).symm.trans
      (hi.trans (MarkedFamilyIso.cartesian_hom_fst b (C.f i) _ _))
  have full {F G : StableMarkedCurveFamily S g n} (m : Ff.obj F ⟶ Ff.obj G) :
      ∃ a : F ⟶ G, Ff.map a = m := by
    let m' (i : C.I₀) : cartesianStableFamily F (C.f i) ⟶
        cartesianStableFamily G (C.f i) := m.hom i
    let e' (i : C.I₀) : cartesianStableFamily F (C.f i) ≅
        cartesianStableFamily G (C.f i) := (Groupoid.isoEquivHom _ _).symm (m' i)
    let e : Ff.obj F ≅ Ff.obj G := Pseudofunctor.DescentData.isoMk e' m.comm
    let H := descendTotalHom C F G m
    let I := descendTotalHom C G F e.inv
    let p := F.prestable.projection
    let q := G.prestable.projection
    have hH (i : C.I₀) : pullback.fst p (C.f i) ≫ H =
        (m' i).iso.hom ≫ pullback.fst q (C.f i) := descendTotalHom_fac C F G m i
    have hI (i : C.I₀) : pullback.fst q (C.f i) ≫ I =
        (m' i).iso.inv ≫ pullback.fst p (C.f i) := descendTotalHom_fac C G F e.inv i
    let := fppfCover_effectiveEpiFamily C
    let := fppfCover_total_effectiveEpiFamily C p
    let := fppfCover_total_effectiveEpiFamily C q
    let a : F ⟶ G :=
      { iso :=
          { hom := H
            inv := I
            hom_inv_id := by
              apply EffectiveEpiFamily.hom_ext _ (fun i => pullback.fst p (C.f i))
              intro i
              rw [← Category.assoc, hH, Category.assoc, hI,
                (m' i).iso.hom_inv_id_assoc, Category.comp_id]
            inv_hom_id := by
              apply EffectiveEpiFamily.hom_ext _ (fun i => pullback.fst q (C.f i))
              intro i
              rw [← Category.assoc, hI, Category.assoc, hH,
                (m' i).iso.inv_hom_id_assoc, Category.comp_id] }
        hom_over := by
          apply EffectiveEpiFamily.hom_ext _ (fun i => pullback.fst p (C.f i))
          intro i
          have hv : (m' i).iso.hom ≫ pullback.snd q (C.f i) =
              pullback.snd p (C.f i) := (m' i).hom_over
          rw [← Category.assoc, hH, Category.assoc, pullback.condition,
            ← Category.assoc (m' i).iso.hom, hv, pullback.condition]
        marks j := by
          apply EffectiveEpiFamily.hom_ext C.X C.f
          intro i
          change C.f i ≫ F.prestable.marks j ≫ H = C.f i ≫ G.prestable.marks j
          have hm : cartesianMarks p (C.f i) F.prestable.marks F.prestable.section_eq j ≫
              (m' i).iso.hom = cartesianMarks q (C.f i) G.prestable.marks
                G.prestable.section_eq j := (m' i).marks j
          rw [← Category.assoc (C.f i),
            ← cartesianMarks_fst p (C.f i) F.prestable.marks F.prestable.section_eq j,
            Category.assoc, hH, ← Category.assoc, hm, cartesianMarks_fst] }
    refine ⟨a, Pseudofunctor.DescentData.hom_ext fun i => ?_⟩
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    apply pullback.hom_ext
    · exact (MarkedFamilyIso.cartesian_hom_fst a (C.f i) _ _).trans (hH i)
    · exact (MarkedFamilyIso.hom_over _).trans (m' i).hom_over.symm
  letI : Ff.Faithful := ⟨fun h => faith _ _ h⟩
  letI : Ff.Full := ⟨fun m => full m⟩
  exact Functor.FullyFaithful.ofFullyFaithful _

/-- The original stable marked family pseudofunctor is a prestack on the
actual fppf topology of schemes. -/
theorem stableMarkedFamily_isPrestack_fppf (g n : ℕ) :
    (M g n).IsPrestack Scheme.fppfTopology := by
  let : Scheme.fppfPrecoverage.HasIsos :=
    ⟨fun f => Scheme.Hom.singleton_mem_fppfPrecoverage f⟩
  apply Pseudofunctor.IsPrestack.of_precoverage (J := Scheme.fppfPrecoverage)
  intro S R hR
  obtain ⟨C, rfl⟩ := Precoverage.mem_iff_exists_zeroHypercover.mp hR
  rw [Pseudofunctor.isPrestackFor_ofArrows_iff]
  exact ⟨stableMarkedFppfToDescentDataFullyFaithful (g := g) (n := n) C⟩

end WP.AlgebraicGeometry.MarkedCurves
