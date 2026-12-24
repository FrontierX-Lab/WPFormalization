import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingWeight

/-! Isomorphism groupoid of the glued family with its ordered components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

open Contract
variable {S T U : Scheme.{0}} {g h m n : ℕ}
    {A : StableMarkedCurveFamily S g (m + 1)} {B : StableMarkedCurveFamily S h (n + 1)}
    {C : StableMarkedCurveFamily T g (m + 1)} {D : StableMarkedCurveFamily T h (n + 1)}

open ComplexEtale WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.Geometry.SectionConormal.BaseChange

variable {E : StableMarkedCurveFamily S g (m + 1)} {F : StableMarkedCurveFamily S h (n + 1)}
    (J : Join A B) (L : Join E F)
    [IsAffine S] [IsReduced S] [IsLocallyNoetherian S]

def constant {X Y : StableMarkedCurveFamily S g n} (e : X ⟶ Y) : Cartesian (𝟙 S) X Y :=
  ⟨e.iso.hom,IsPullback.of_horiz_isIso ⟨e.hom_over.trans (Category.comp_id _).symm⟩,
    fun t => (e.marks t).trans (Category.id_comp _).symm⟩

def branch (u : A ⟶ E) (v : B ⟶ F) : J.family ⟶ L.family := by
  let w := J.map L (constant u) (constant v)
  let _ := w.square.isIso_fst_of_isIso inferInstance
  exact ⟨asIso w.total,w.square.w.trans (Category.comp_id _),
    fun t => (w.marks t).trans (Category.id_comp _)⟩

theorem branch_i (u : A ⟶ E) (v : B ⟶ F) :
    J.i ≫ (branch J L u v).iso.hom = u.iso.hom ≫ L.i := J.map_i _ _ _

theorem branch_j (u : A ⟶ E) (v : B ⟶ F) :
    J.j ≫ (branch J L u v).iso.hom = v.iso.hom ≫ L.j := J.map_j _ _ _

def branchEquiv : ((A ⟶ E) × (B ⟶ F)) ≃ {w : J.family ⟶ L.family // Preserves J L w} := by
  let w : ((A ⟶ E) × (B ⟶ F)) → {w : J.family ⟶ L.family // Preserves J L w} :=
    fun z => ⟨branch J L z.1 z.2,preserves_of_sides J L z.1 z.2
      (branch_i J L _ _) (branch_j J L _ _)⟩
  apply Equiv.ofBijective w
  constructor
  · rintro ⟨u,v⟩ ⟨u',v'⟩ h
    have e : branch J L u v = branch J L u' v' := congrArg Subtype.val h
    apply Prod.ext
    · change u = u'
      apply MarkedFamilyIso.ext_iso
      apply Iso.ext
      apply (cancel_mono L.i).mp
      rw [← branch_i J L u v,← branch_i J L u' v',e]
    change v = v'
    apply MarkedFamilyIso.ext_iso
    apply Iso.ext
    apply (cancel_mono L.j).mp
    rw [← branch_j J L u v,← branch_j J L u' v',e]
  intro z
  obtain ⟨u,v,hu,hv⟩ := restrict J L z.val z.property
  refine ⟨(u,v),Subtype.ext ?_⟩
  change branch J L u v = z.val
  let _ := chart_reduced J.family
  exact MarkedFamilyIso.ext_iso (Iso.ext (J.pushout.hom_ext
    ((branch_i J L u v).trans hu.symm) ((branch_j J L u v).trans hv.symm)))

theorem branchEquiv_apply (u : A ⟶ E) (v : B ⟶ F) :
    (branchEquiv J L (u,v)).val = branch J L u v := rfl

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
