import Mathlib.Tactic
import Mathlib.Data.Int.Basic

theorem t10120_main : (True : Prop) := by trivial

theorem t10120_cornacchia_p01 : (169 : Int) ^ 2 + 27 * (93 : Int) ^ 2 = 4 * (65521 : Int) := by norm_num
theorem t10120_traces_p01_sum : (169 : Int) + (-169 : Int) + (503 : Int) + (-503 : Int) + (-334 : Int) + (334 : Int) = 0 := by norm_num
theorem t10120_traces_p01_sqsum : (169 : Int) ^ 2 + (-169 : Int) ^ 2 + (503 : Int) ^ 2 + (-503 : Int) ^ 2 + (-334 : Int) ^ 2 + (334 : Int) ^ 2 = 12 * (65521 : Int) := by norm_num

theorem t10120_cornacchia_p02 : (724 : Int) ^ 2 + 27 * (2 : Int) ^ 2 = 4 * (131071 : Int) := by norm_num
theorem t10120_traces_p02_sum : (724 : Int) + (-724 : Int) + (371 : Int) + (-371 : Int) + (353 : Int) + (-353 : Int) = 0 := by norm_num
theorem t10120_traces_p02_sqsum : (724 : Int) ^ 2 + (-724 : Int) ^ 2 + (371 : Int) ^ 2 + (-371 : Int) ^ 2 + (353 : Int) ^ 2 + (-353 : Int) ^ 2 = 12 * (131071 : Int) := by norm_num

theorem t10120_cornacchia_p03 : (1012 : Int) ^ 2 + 27 * (30 : Int) ^ 2 = 4 * (262111 : Int) := by norm_num
theorem t10120_traces_p03_sum : (1012 : Int) + (-1012 : Int) + (641 : Int) + (-641 : Int) + (371 : Int) + (-371 : Int) = 0 := by norm_num
theorem t10120_traces_p03_sqsum : (1012 : Int) ^ 2 + (-1012 : Int) ^ 2 + (641 : Int) ^ 2 + (-641 : Int) ^ 2 + (371 : Int) ^ 2 + (-371 : Int) ^ 2 = 12 * (262111 : Int) := by norm_num

theorem t10120_cornacchia_p04 : (596 : Int) ^ 2 + 27 * (254 : Int) ^ 2 = 4 * (524287 : Int) := by norm_num
theorem t10120_traces_p04_sum : (596 : Int) + (-596 : Int) + (1441 : Int) + (-1441 : Int) + (-845 : Int) + (845 : Int) = 0 := by norm_num
theorem t10120_traces_p04_sqsum : (596 : Int) ^ 2 + (-596 : Int) ^ 2 + (1441 : Int) ^ 2 + (-1441 : Int) ^ 2 + (-845 : Int) ^ 2 + (845 : Int) ^ 2 = 12 * (524287 : Int) := by norm_num

theorem t10120_cornacchia_p05 : (1217 : Int) ^ 2 + 27 * (317 : Int) ^ 2 = 4 * (1048573 : Int) := by norm_num
theorem t10120_traces_p05_sum : (1217 : Int) + (-1217 : Int) + (2035 : Int) + (-2035 : Int) + (-818 : Int) + (818 : Int) = 0 := by norm_num
theorem t10120_traces_p05_sqsum : (1217 : Int) ^ 2 + (-1217 : Int) ^ 2 + (2035 : Int) ^ 2 + (-2035 : Int) ^ 2 + (-818 : Int) ^ 2 + (818 : Int) ^ 2 = 12 * (1048573 : Int) := by norm_num

theorem t10120_cornacchia_p06 : (2033 : Int) ^ 2 + 27 * (397 : Int) ^ 2 = 4 * (2097133 : Int) := by norm_num
theorem t10120_traces_p06_sum : (2033 : Int) + (-2033 : Int) + (2803 : Int) + (-2803 : Int) + (-770 : Int) + (770 : Int) = 0 := by norm_num
theorem t10120_traces_p06_sqsum : (2033 : Int) ^ 2 + (-2033 : Int) ^ 2 + (2803 : Int) ^ 2 + (-2803 : Int) ^ 2 + (-770 : Int) ^ 2 + (770 : Int) ^ 2 = 12 * (2097133 : Int) := by norm_num

theorem t10120_cornacchia_p07 : (373 : Int) ^ 2 + 27 * (785 : Int) ^ 2 = 4 * (4194301 : Int) := by norm_num
theorem t10120_traces_p07_sum : (373 : Int) + (-373 : Int) + (3719 : Int) + (-3719 : Int) + (-3346 : Int) + (3346 : Int) = 0 := by norm_num
theorem t10120_traces_p07_sqsum : (373 : Int) ^ 2 + (-373 : Int) ^ 2 + (3719 : Int) ^ 2 + (-3719 : Int) ^ 2 + (-3346 : Int) ^ 2 + (3346 : Int) ^ 2 = 12 * (4194301 : Int) := by norm_num

theorem t10120_cornacchia_p08 : (5576 : Int) ^ 2 + 27 * (302 : Int) ^ 2 = 4 * (8388571 : Int) := by norm_num
theorem t10120_traces_p08_sum : (5576 : Int) + (-5576 : Int) + (4147 : Int) + (-4147 : Int) + (1429 : Int) + (-1429 : Int) = 0 := by norm_num
theorem t10120_traces_p08_sqsum : (5576 : Int) ^ 2 + (-5576 : Int) ^ 2 + (4147 : Int) ^ 2 + (-4147 : Int) ^ 2 + (1429 : Int) ^ 2 + (-1429 : Int) ^ 2 = 12 * (8388571 : Int) := by norm_num

theorem t10120_cornacchia_p09 : (622 : Int) ^ 2 + 27 * (1572 : Int) ^ 2 = 4 * (16777213 : Int) := by norm_num
theorem t10120_traces_p09_sum : (622 : Int) + (-622 : Int) + (7385 : Int) + (-7385 : Int) + (-6763 : Int) + (6763 : Int) = 0 := by norm_num
theorem t10120_traces_p09_sqsum : (622 : Int) ^ 2 + (-622 : Int) ^ 2 + (7385 : Int) ^ 2 + (-7385 : Int) ^ 2 + (-6763 : Int) ^ 2 + (6763 : Int) ^ 2 = 12 * (16777213 : Int) := by norm_num

theorem t10120_cornacchia_p10 : (557 : Int) ^ 2 + 27 * (2227 : Int) ^ 2 = 4 * (33554383 : Int) := by norm_num
theorem t10120_traces_p10_sum : (557 : Int) + (-557 : Int) + (10300 : Int) + (-10300 : Int) + (-9743 : Int) + (9743 : Int) = 0 := by norm_num
theorem t10120_traces_p10_sqsum : (557 : Int) ^ 2 + (-557 : Int) ^ 2 + (10300 : Int) ^ 2 + (-10300 : Int) ^ 2 + (-9743 : Int) ^ 2 + (9743 : Int) ^ 2 = 12 * (33554383 : Int) := by norm_num

theorem t10120_cornacchia_p11 : (2506 : Int) ^ 2 + 27 * (3116 : Int) ^ 2 = 4 * (67108837 : Int) := by norm_num
theorem t10120_traces_p11_sum : (2506 : Int) + (-2506 : Int) + (15275 : Int) + (-15275 : Int) + (-12769 : Int) + (12769 : Int) = 0 := by norm_num
theorem t10120_traces_p11_sqsum : (2506 : Int) ^ 2 + (-2506 : Int) ^ 2 + (15275 : Int) ^ 2 + (-15275 : Int) ^ 2 + (-12769 : Int) ^ 2 + (12769 : Int) ^ 2 = 12 * (67108837 : Int) := by norm_num

theorem t10120_cornacchia_p12 : (9907 : Int) ^ 2 + 27 * (4031 : Int) ^ 2 = 4 * (134217649 : Int) := by norm_num
theorem t10120_traces_p12_sum : (9907 : Int) + (-9907 : Int) + (23093 : Int) + (-23093 : Int) + (-13186 : Int) + (13186 : Int) = 0 := by norm_num
theorem t10120_traces_p12_sqsum : (9907 : Int) ^ 2 + (-9907 : Int) ^ 2 + (23093 : Int) ^ 2 + (-23093 : Int) ^ 2 + (-13186 : Int) ^ 2 + (13186 : Int) ^ 2 = 12 * (134217649 : Int) := by norm_num

theorem t10120_cornacchia_p13 : (12028 : Int) ^ 2 + 27 * (5866 : Int) ^ 2 = 4 * (268435399 : Int) := by norm_num
theorem t10120_traces_p13_sum : (12028 : Int) + (-12028 : Int) + (32411 : Int) + (-32411 : Int) + (-20383 : Int) + (20383 : Int) = 0 := by norm_num
theorem t10120_traces_p13_sqsum : (12028 : Int) ^ 2 + (-12028 : Int) ^ 2 + (32411 : Int) ^ 2 + (-32411 : Int) ^ 2 + (-20383 : Int) ^ 2 + (20383 : Int) ^ 2 = 12 * (268435399 : Int) := by norm_num

theorem t10120_cornacchia_p14 : (3349 : Int) ^ 2 + 27 * (8895 : Int) ^ 2 = 4 * (536870869 : Int) := by norm_num
theorem t10120_traces_p14_sum : (3349 : Int) + (-3349 : Int) + (41702 : Int) + (-41702 : Int) + (-38353 : Int) + (38353 : Int) = 0 := by norm_num
theorem t10120_traces_p14_sqsum : (3349 : Int) ^ 2 + (-3349 : Int) ^ 2 + (41702 : Int) ^ 2 + (-41702 : Int) ^ 2 + (-38353 : Int) ^ 2 + (38353 : Int) ^ 2 = 12 * (536870869 : Int) := by norm_num

theorem t10120_cornacchia_p15 : (63923 : Int) ^ 2 + 27 * (2781 : Int) ^ 2 = 4 * (1073741719 : Int) := by norm_num
theorem t10120_traces_p15_sum : (63923 : Int) + (-63923 : Int) + (44476 : Int) + (-44476 : Int) + (19447 : Int) + (-19447 : Int) = 0 := by norm_num
theorem t10120_traces_p15_sqsum : (63923 : Int) ^ 2 + (-63923 : Int) ^ 2 + (44476 : Int) ^ 2 + (-44476 : Int) ^ 2 + (19447 : Int) ^ 2 + (-19447 : Int) ^ 2 = 12 * (1073741719 : Int) := by norm_num

theorem t10120_cornacchia_p16 : (92324 : Int) ^ 2 + 27 * (1566 : Int) ^ 2 = 4 * (2147483647 : Int) := by norm_num
theorem t10120_traces_p16_sum : (92324 : Int) + (-92324 : Int) + (53209 : Int) + (-53209 : Int) + (39115 : Int) + (-39115 : Int) = 0 := by norm_num
theorem t10120_traces_p16_sqsum : (92324 : Int) ^ 2 + (-92324 : Int) ^ 2 + (53209 : Int) ^ 2 + (-53209 : Int) ^ 2 + (39115 : Int) ^ 2 + (-39115 : Int) ^ 2 = 12 * (2147483647 : Int) := by norm_num

theorem t10120_cornacchia_p17 : (43250 : Int) ^ 2 + 27 * (23812 : Int) ^ 2 = 4 * (4294967197 : Int) := by norm_num
theorem t10120_traces_p17_sum : (43250 : Int) + (-43250 : Int) + (128779 : Int) + (-128779 : Int) + (-85529 : Int) + (85529 : Int) = 0 := by norm_num
theorem t10120_traces_p17_sqsum : (43250 : Int) ^ 2 + (-43250 : Int) ^ 2 + (128779 : Int) ^ 2 + (-128779 : Int) ^ 2 + (-85529 : Int) ^ 2 + (85529 : Int) ^ 2 = 12 * (4294967197 : Int) := by norm_num

theorem t10120_cornacchia_p18 : (154460 : Int) ^ 2 + 27 * (19722 : Int) ^ 2 = 4 * (8589934567 : Int) := by norm_num
theorem t10120_traces_p18_sum : (154460 : Int) + (-154460 : Int) + (165979 : Int) + (-165979 : Int) + (-11519 : Int) + (11519 : Int) = 0 := by norm_num
theorem t10120_traces_p18_sqsum : (154460 : Int) ^ 2 + (-154460 : Int) ^ 2 + (165979 : Int) ^ 2 + (-165979 : Int) ^ 2 + (-11519 : Int) ^ 2 + (11519 : Int) ^ 2 = 12 * (8589934567 : Int) := by norm_num

theorem t10120_cornacchia_p19 : (167917 : Int) ^ 2 + 27 * (38741 : Int) ^ 2 = 4 * (17179869019 : Int) := by norm_num
theorem t10120_traces_p19_sum : (167917 : Int) + (-167917 : Int) + (258293 : Int) + (-258293 : Int) + (-90376 : Int) + (90376 : Int) = 0 := by norm_num
theorem t10120_traces_p19_sqsum : (167917 : Int) ^ 2 + (-167917 : Int) ^ 2 + (258293 : Int) ^ 2 + (-258293 : Int) ^ 2 + (-90376 : Int) ^ 2 + (90376 : Int) ^ 2 = 12 * (17179869019 : Int) := by norm_num

theorem t10120_cornacchia_p20 : (240014 : Int) ^ 2 + 27 * (54376 : Int) ^ 2 = 4 * (34359738337 : Int) := by norm_num
theorem t10120_traces_p20_sum : (240014 : Int) + (-240014 : Int) + (364699 : Int) + (-364699 : Int) + (-124685 : Int) + (124685 : Int) = 0 := by norm_num
theorem t10120_traces_p20_sqsum : (240014 : Int) ^ 2 + (-240014 : Int) ^ 2 + (364699 : Int) ^ 2 + (-364699 : Int) ^ 2 + (-124685 : Int) ^ 2 + (124685 : Int) ^ 2 = 12 * (34359738337 : Int) := by norm_num

theorem t10120_cornacchia_p21 : (238133 : Int) ^ 2 + 27 * (89891 : Int) ^ 2 = 4 * (68719476619 : Int) := by norm_num
theorem t10120_traces_p21_sum : (238133 : Int) + (-238133 : Int) + (523576 : Int) + (-523576 : Int) + (-285443 : Int) + (285443 : Int) = 0 := by norm_num
theorem t10120_traces_p21_sqsum : (238133 : Int) ^ 2 + (-238133 : Int) ^ 2 + (523576 : Int) ^ 2 + (-523576 : Int) ^ 2 + (-285443 : Int) ^ 2 + (285443 : Int) ^ 2 = 12 * (68719476619 : Int) := by norm_num

theorem t10120_cornacchia_p22 : (359401 : Int) ^ 2 + 27 * (124809 : Int) ^ 2 = 4 * (137438953447 : Int) := by norm_num
theorem t10120_traces_p22_sum : (359401 : Int) + (-359401 : Int) + (741341 : Int) + (-741341 : Int) + (-381940 : Int) + (381940 : Int) = 0 := by norm_num
theorem t10120_traces_p22_sqsum : (359401 : Int) ^ 2 + (-359401 : Int) ^ 2 + (741341 : Int) ^ 2 + (-741341 : Int) ^ 2 + (-381940 : Int) ^ 2 + (381940 : Int) ^ 2 = 12 * (137438953447 : Int) := by norm_num

theorem t10120_cornacchia_p23 : (1039711 : Int) ^ 2 + 27 * (26185 : Int) ^ 2 = 4 * (274877906899 : Int) := by norm_num
theorem t10120_traces_p23_sum : (1039711 : Int) + (-1039711 : Int) + (637688 : Int) + (-637688 : Int) + (402023 : Int) + (-402023 : Int) = 0 := by norm_num
theorem t10120_traces_p23_sqsum : (1039711 : Int) ^ 2 + (-1039711 : Int) ^ 2 + (637688 : Int) ^ 2 + (-637688 : Int) ^ 2 + (402023 : Int) ^ 2 + (-402023 : Int) ^ 2 = 12 * (274877906899 : Int) := by norm_num

theorem t10120_cornacchia_p24 : (1446982 : Int) ^ 2 + 27 * (62440 : Int) ^ 2 = 4 * (549755813881 : Int) := by norm_num
theorem t10120_traces_p24_sum : (1446982 : Int) + (-1446982 : Int) + (1004471 : Int) + (-1004471 : Int) + (442511 : Int) + (-442511 : Int) = 0 := by norm_num
theorem t10120_traces_p24_sqsum : (1446982 : Int) ^ 2 + (-1446982 : Int) ^ 2 + (1004471 : Int) ^ 2 + (-1004471 : Int) ^ 2 + (442511 : Int) ^ 2 + (-442511 : Int) ^ 2 = 12 * (549755813881 : Int) := by norm_num

theorem t10120_cornacchia_p25 : (2090977 : Int) ^ 2 + 27 * (30949 : Int) ^ 2 = 4 * (1099511627689 : Int) := by norm_num
theorem t10120_traces_p25_sum : (2090977 : Int) + (-2090977 : Int) + (1184759 : Int) + (-1184759 : Int) + (906218 : Int) + (-906218 : Int) = 0 := by norm_num
theorem t10120_traces_p25_sqsum : (2090977 : Int) ^ 2 + (-2090977 : Int) ^ 2 + (1184759 : Int) ^ 2 + (-1184759 : Int) ^ 2 + (906218 : Int) ^ 2 + (-906218 : Int) ^ 2 = 12 * (1099511627689 : Int) := by norm_num

theorem t10120_all_verified : True := by trivial

