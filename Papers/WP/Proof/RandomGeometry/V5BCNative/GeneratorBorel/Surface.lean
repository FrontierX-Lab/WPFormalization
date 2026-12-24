import Papers.WP.Proof.RandomGeometry.V5BCNative.GeneratorBorel.State
import Papers.WP.Proof.Local.SurfaceRooting.SurfaceBorel

/-! Literal actual SurfaceGroup and actual root-frame conjugation from
countable generator tables. Normal discrete/torsionfree proofs are explicit;
actual code→developing table measurability is NOT supplied by this adapter. -/
noncomputable section
open Set MeasureTheory
namespace WP.V5.Brownian.BC.GeneratorBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral

def tableSurface (q : ClosedGeneratorTable) (h : IsSurfaceGroup (tableState q)) : SurfaceGroup :=
  ⟨tableState q,h⟩

lemma measurable_tableSurface_family {A : Type*} [MeasurableSpace A]
    (g : A → ℕ → PSL2) (hg : ∀ i,Measurable (fun a => g a i))
    (hc : ∀ a,IsClosed (Subgroup.closure (Set.range (g a)) : Set PSL2))
    (hs : ∀ a,IsSurfaceGroup (tableState ⟨g a,hc a⟩)) :
    Measurable (fun a => tableSurface ⟨g a,hc a⟩ (hs a)) :=
  (measurable_tableState_family g hg hc).subtype_mk

lemma measurable_framed_tableSurface_family {A : Type*} [MeasurableSpace A]
    (g : A → ℕ → PSL2) (hg : ∀ i,Measurable (fun a => g a i))
    (hc : ∀ a,IsClosed (Subgroup.closure (Set.range (g a)) : Set PSL2))
    (hs : ∀ a,IsSurfaceGroup (tableState ⟨g a,hc a⟩))
    (f : A → PSL2) (hf : Measurable f) :
    Measurable (fun a => reframedSurface (tableSurface ⟨g a,hc a⟩ (hs a)) (f a)) :=
  WP.V5.Local.SurfaceRooting.measurable_reframedSurface.comp
    ((measurable_tableSurface_family g hg hc hs).prodMk hf)

end WP.V5.Brownian.BC.GeneratorBorel
