// Lean compiler output
// Module: LeanReceipts.Block0
// Imports: public import Init public meta import Init public import LeanReceipts.Statement
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
uint8_t lp_LeanReceipts_termSat(lean_object*, lean_object*);
uint8_t lp_LeanReceipts_List_any___at___00wCheck12_spec__0(lean_object*, lean_object*);
lean_object* lp_LeanReceipts_List_foldl___at___00load12_spec__0(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* l_List_appendTR___redArg(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_Dual_covers(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Dual_covers___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_Dual_errsOn(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Dual_errsOn___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_Dual_admissible(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Dual_admissible___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Dual_loadW(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Dual_loadW___boxed(lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_List_all___at___00Dual_dualFeasibleScan_spec__0(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_List_all___at___00Dual_dualFeasibleScan_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_Dual_dualFeasibleScan(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Dual_dualFeasibleScan___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_List_foldl___at___00Dual_dualMass_spec__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_List_foldl___at___00Dual_dualMass_spec__0___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Dual_dualMass(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Dual_dualMass___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_LeanReceipts_Dual_extendW(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT uint8_t lp_LeanReceipts_Dual_covers(lean_object* v_t_1_, lean_object* v_p_2_){
_start:
{
uint8_t v___x_3_; 
v___x_3_ = lp_LeanReceipts_termSat(v_t_1_, v_p_2_);
return v___x_3_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Dual_covers___boxed(lean_object* v_t_4_, lean_object* v_p_5_){
_start:
{
uint8_t v_res_6_; lean_object* v_r_7_; 
v_res_6_ = lp_LeanReceipts_Dual_covers(v_t_4_, v_p_5_);
lean_dec(v_p_5_);
lean_dec(v_t_4_);
v_r_7_ = lean_box(v_res_6_);
return v_r_7_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_Dual_errsOn(lean_object* v_t_8_, lean_object* v_off_9_){
_start:
{
uint8_t v___x_10_; 
v___x_10_ = lp_LeanReceipts_List_any___at___00wCheck12_spec__0(v_t_8_, v_off_9_);
return v___x_10_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Dual_errsOn___boxed(lean_object* v_t_11_, lean_object* v_off_12_){
_start:
{
uint8_t v_res_13_; lean_object* v_r_14_; 
v_res_13_ = lp_LeanReceipts_Dual_errsOn(v_t_11_, v_off_12_);
lean_dec(v_off_12_);
lean_dec(v_t_11_);
v_r_14_ = lean_box(v_res_13_);
return v_r_14_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_Dual_admissible(lean_object* v_t_15_, lean_object* v_off_16_){
_start:
{
uint8_t v___x_17_; 
v___x_17_ = lp_LeanReceipts_List_any___at___00wCheck12_spec__0(v_t_15_, v_off_16_);
if (v___x_17_ == 0)
{
uint8_t v___x_18_; 
v___x_18_ = 1;
return v___x_18_;
}
else
{
uint8_t v___x_19_; 
v___x_19_ = 0;
return v___x_19_;
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Dual_admissible___boxed(lean_object* v_t_20_, lean_object* v_off_21_){
_start:
{
uint8_t v_res_22_; lean_object* v_r_23_; 
v_res_22_ = lp_LeanReceipts_Dual_admissible(v_t_20_, v_off_21_);
lean_dec(v_off_21_);
lean_dec(v_t_20_);
v_r_23_ = lean_box(v_res_22_);
return v_r_23_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Dual_loadW(lean_object* v_t_24_, lean_object* v_wps_25_){
_start:
{
lean_object* v___x_26_; lean_object* v___x_27_; 
v___x_26_ = lean_unsigned_to_nat(0u);
v___x_27_ = lp_LeanReceipts_List_foldl___at___00load12_spec__0(v_t_24_, v___x_26_, v_wps_25_);
return v___x_27_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Dual_loadW___boxed(lean_object* v_t_28_, lean_object* v_wps_29_){
_start:
{
lean_object* v_res_30_; 
v_res_30_ = lp_LeanReceipts_Dual_loadW(v_t_28_, v_wps_29_);
lean_dec(v_wps_29_);
lean_dec(v_t_28_);
return v_res_30_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_List_all___at___00Dual_dualFeasibleScan_spec__0(lean_object* v_off_31_, lean_object* v_wps_32_, lean_object* v_cap_33_, lean_object* v_x_34_){
_start:
{
if (lean_obj_tag(v_x_34_) == 0)
{
uint8_t v___x_35_; 
v___x_35_ = 1;
return v___x_35_;
}
else
{
lean_object* v_head_36_; lean_object* v_tail_37_; uint8_t v___x_38_; 
v_head_36_ = lean_ctor_get(v_x_34_, 0);
v_tail_37_ = lean_ctor_get(v_x_34_, 1);
v___x_38_ = lp_LeanReceipts_List_any___at___00wCheck12_spec__0(v_head_36_, v_off_31_);
if (v___x_38_ == 0)
{
lean_object* v___x_39_; uint8_t v___x_40_; 
v___x_39_ = lp_LeanReceipts_Dual_loadW(v_head_36_, v_wps_32_);
v___x_40_ = lean_nat_dec_le(v___x_39_, v_cap_33_);
lean_dec(v___x_39_);
if (v___x_40_ == 0)
{
return v___x_40_;
}
else
{
v_x_34_ = v_tail_37_;
goto _start;
}
}
else
{
v_x_34_ = v_tail_37_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_List_all___at___00Dual_dualFeasibleScan_spec__0___boxed(lean_object* v_off_43_, lean_object* v_wps_44_, lean_object* v_cap_45_, lean_object* v_x_46_){
_start:
{
uint8_t v_res_47_; lean_object* v_r_48_; 
v_res_47_ = lp_LeanReceipts_List_all___at___00Dual_dualFeasibleScan_spec__0(v_off_43_, v_wps_44_, v_cap_45_, v_x_46_);
lean_dec(v_x_46_);
lean_dec(v_cap_45_);
lean_dec(v_wps_44_);
lean_dec(v_off_43_);
v_r_48_ = lean_box(v_res_47_);
return v_r_48_;
}
}
LEAN_EXPORT uint8_t lp_LeanReceipts_Dual_dualFeasibleScan(lean_object* v_off_49_, lean_object* v_wps_50_, lean_object* v_cap_51_, lean_object* v_patterns_52_){
_start:
{
uint8_t v___x_53_; 
v___x_53_ = lp_LeanReceipts_List_all___at___00Dual_dualFeasibleScan_spec__0(v_off_49_, v_wps_50_, v_cap_51_, v_patterns_52_);
return v___x_53_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Dual_dualFeasibleScan___boxed(lean_object* v_off_54_, lean_object* v_wps_55_, lean_object* v_cap_56_, lean_object* v_patterns_57_){
_start:
{
uint8_t v_res_58_; lean_object* v_r_59_; 
v_res_58_ = lp_LeanReceipts_Dual_dualFeasibleScan(v_off_54_, v_wps_55_, v_cap_56_, v_patterns_57_);
lean_dec(v_patterns_57_);
lean_dec(v_cap_56_);
lean_dec(v_wps_55_);
lean_dec(v_off_54_);
v_r_59_ = lean_box(v_res_58_);
return v_r_59_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_List_foldl___at___00Dual_dualMass_spec__0(lean_object* v_x_60_, lean_object* v_x_61_){
_start:
{
if (lean_obj_tag(v_x_61_) == 0)
{
return v_x_60_;
}
else
{
lean_object* v_head_62_; lean_object* v_tail_63_; lean_object* v_snd_64_; lean_object* v___x_65_; 
v_head_62_ = lean_ctor_get(v_x_61_, 0);
v_tail_63_ = lean_ctor_get(v_x_61_, 1);
v_snd_64_ = lean_ctor_get(v_head_62_, 1);
v___x_65_ = lean_nat_add(v_x_60_, v_snd_64_);
lean_dec(v_x_60_);
v_x_60_ = v___x_65_;
v_x_61_ = v_tail_63_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_List_foldl___at___00Dual_dualMass_spec__0___boxed(lean_object* v_x_67_, lean_object* v_x_68_){
_start:
{
lean_object* v_res_69_; 
v_res_69_ = lp_LeanReceipts_List_foldl___at___00Dual_dualMass_spec__0(v_x_67_, v_x_68_);
lean_dec(v_x_68_);
return v_res_69_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Dual_dualMass(lean_object* v_wps_70_){
_start:
{
lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_71_ = lean_unsigned_to_nat(0u);
v___x_72_ = lp_LeanReceipts_List_foldl___at___00Dual_dualMass_spec__0(v___x_71_, v_wps_70_);
return v___x_72_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Dual_dualMass___boxed(lean_object* v_wps_73_){
_start:
{
lean_object* v_res_74_; 
v_res_74_ = lp_LeanReceipts_Dual_dualMass(v_wps_73_);
lean_dec(v_wps_73_);
return v_res_74_;
}
}
LEAN_EXPORT lean_object* lp_LeanReceipts_Dual_extendW(lean_object* v_wps_75_, lean_object* v_p_76_, lean_object* v_wp_77_){
_start:
{
lean_object* v___x_78_; lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_78_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_78_, 0, v_p_76_);
lean_ctor_set(v___x_78_, 1, v_wp_77_);
v___x_79_ = lean_box(0);
v___x_80_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_80_, 0, v___x_78_);
lean_ctor_set(v___x_80_, 1, v___x_79_);
v___x_81_ = l_List_appendTR___redArg(v_wps_75_, v___x_80_);
return v___x_81_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_LeanReceipts_LeanReceipts_Statement(uint8_t builtin);
void lean_initialize_runtime_module();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_LeanReceipts_LeanReceipts_Block0(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize_runtime_module();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_LeanReceipts_LeanReceipts_Statement(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
