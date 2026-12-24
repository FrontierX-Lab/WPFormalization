import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteGraftBorel.Addresses

/-! Borel literal PSL chart products of the actual infinite marked graft,
with the original red-root normalization and REQUIRED middle half-turn. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.InfiniteGraftBorel
open MeasureTheory Common VertexRoot RootForestGeometry CanonicalGraftAtlas SideDevelopment
open WP.V5.Brownian.BC.Geometry WP.V5.Local

def patchChart (p : PatchShape) (d : Fibre p) (i : InteriorIndex p) : PSL2 :=
  CodeCoordinates.chartAt (VertexRoot.patchCode (fibreGraft p d)) (interiorAddress p i)

def normalizingFrame (p : PatchShape) (d : Fibre p) : PSL2 :=
  (patchChart p d d.1.2.1)⁻¹

def stubChart (p : PatchShape) (d : Fibre p) (j : BlackPort p) : PSL2 :=
  CodeCoordinates.chartAt (VertexRoot.patchCode (fibreGraft p d)) (stubAddress p j)

def childPrefix (p : PatchShape) (d : Fibre p) (j : BlackPort p) : PSL2 :=
  normalizingFrame p d * (stubChart p d j * developingStep 0 0 0)

theorem base_patch_chart_eq (p : PatchShape) (d : Fibre p) (i : InteriorIndex p) :
    baseChart (fibreGraft p d) (Sum.inl i)=patchChart p d i := by
  change CodeCoordinates.chartAt _ (patchVertex (fibreGraft p d) i).val=_
  erw [patchVertex_address (fibreGraft p d) i]
  rfl

theorem normalizingFrame_actual (p : PatchShape) (d : Fibre p) :
    normalizingFrame p d=(baseChart (fibreGraft p d) (Sum.inl (fibreGraft p d).mark.1))⁻¹ := by
  change normalizingFrame p d=(baseChart (fibreGraft p d) (Sum.inl d.1.2.1))⁻¹
  rw [base_patch_chart_eq p d d.1.2.1]
  rfl

theorem canonical_chart_left (p : PatchShape) (d : Fibre p) (i : InteriorIndex p) :
    (canonicalGraftAtlas (fibreGraft p d)).chart (Sum.inl i)=
      normalizingFrame p d*patchChart p d i := by
  change (baseChart _ _)⁻¹*baseChart _ _=_
  erw [←normalizingFrame_actual p d,base_patch_chart_eq p d i]

theorem canonical_chart_right (p : PatchShape) (d : Fibre p) (j : BlackPort p)
    (v : RealChildVertex ((fibreGraft p d).children j)) :
    (canonicalGraftAtlas (fibreGraft p d)).chart (Sum.inr ⟨j,v⟩)=
      childPrefix p d j*CodeCoordinates.chartAt ((fibreGraft p d).children j) v.val.val := by
  change (baseChart _ _)⁻¹*
    ((canonicalCodeAtlas (VertexRoot.patchCode (fibreGraft p d))).chart
      (blackStub (fibreGraft p d) j)*developingStep 0 0 0*
        CodeCoordinates.chartAt ((fibreGraft p d).children j) v.val.val)=_
  rw [←normalizingFrame_actual]
  change normalizingFrame p d*
    (CodeCoordinates.chartAt _ (blackStub (fibreGraft p d) j).val*developingStep 0 0 0*
      CodeCoordinates.chartAt ((fibreGraft p d).children j) v.val.val)=_
  erw [blackStub_address (fibreGraft p d) j]
  exact (mul_assoc _ _ _).symm

@[fun_prop] theorem measurable_patchChart (p : PatchShape) :
    Measurable (fun q : Fibre p × InteriorIndex p => patchChart p q.1 q.2) :=
  CodeCoordinates.measurable_chartAt.comp
    (((measurable_fibrePatchCode p).comp measurable_fst).prodMk
      ((measurable_interiorAddress p).comp measurable_snd))

@[fun_prop] theorem measurable_normalizingFrame (p : PatchShape) : Measurable (normalizingFrame p) :=
  ((measurable_patchChart p).comp (measurable_id.prodMk
    ((measurable_markIndex p).comp measurable_fst.snd))).inv

@[fun_prop] theorem measurable_stubChart (p : PatchShape) (j : BlackPort p) :
    Measurable (fun d => stubChart p d j) :=
  CodeCoordinates.measurable_chartAt.comp ((measurable_fibrePatchCode p).prodMk measurable_const)

@[fun_prop] theorem measurable_childPrefix (p : PatchShape) (j : BlackPort p) :
    Measurable (fun d => childPrefix p d j) :=
  (measurable_normalizingFrame p).mul ((measurable_stubChart p j).mul_const (developingStep 0 0 0))

end WP.V5.Brownian.BC.InfiniteGraftBorel
