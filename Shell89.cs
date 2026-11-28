using System;
using System.Collections.Generic;
using System.Numerics;

// Three-dimensional zero-field conditional-spin expansion, indexed by source
// sites. Lexicographic ordering and translation leave the correlation unchanged.
public class Shell89 {
    readonly int limit;
    readonly long[,] local;
    readonly Dictionary<string,long> memo = new Dictionary<string,long>();
    readonly int[] dir = {4096,-4096,64,-64,1,-1};
    readonly Dictionary<int, Patch[]> stars = new Dictionary<int,Patch[]>();
    class Patch { public int[] sites; public ulong[] cut; public int mask, first; }
    int Count(int x) => BitOperations.PopCount((uint)x);
    public Shell89(int order) {
        limit=order;
        local=new long[order+1,64];
        checked {
            for(int n=0;n<=order;n++) for(int m=0;m<64;m++){
                long a=Count(m)==n && (n%2==1) ? 1:0;
                for(int b=1;b<64;b++){
                    int k=Count(b);
                    if(k%2==0 && k<=n) a-=local[n-k,m^b];
                }
                local[n,m]=a;
            }
        }
    }
    Patch[] Star(int p) {
        if(stars.TryGetValue(p,out var existing)) return existing;
        var list=new List<Patch>();
        for(int m=1;m<64;m++) if(Count(m)%2==1) {
            var points=new List<int>(); var cut=new ulong[3];
            for(int j=0;j<6;j++) if((m&(1<<j))!=0){
                points.Add(p+dir[j]);
                int axis=j/2;
                int coord=(p>>(12-axis*6))&63;
                cut[axis]^=1UL<<(coord-(j%2));
            }
            points.Sort();
            list.Add(new Patch{sites=points.ToArray(),cut=cut,mask=m,first=Count(m)});
        }
        return stars[p]=list.ToArray();
    }
    int[] Update(int[] old,int[] add) {
        int[] v=new int[old.Length-1+add.Length];
        int i=1,j=0,k=0;
        while(i<old.Length || j<add.Length) {
            if(j==add.Length || (i<old.Length && old[i]<add[j])) v[k++]=old[i++];
            else if(i==old.Length || add[j]<old[i]) v[k++]=add[j++];
            else { i++; j++; }
        }
        if(k!=v.Length) Array.Resize(ref v,k);
        return v;
    }
    static long Choose(int a,int b) {
        long c=1;
        for(int j=1;j<=b;j++) c=c*(a-j+1)/j;
        return c;
    }
    long Value(int[] v, int n, ulong x,ulong y,ulong z) {
        if(v.Length==0) return n==0 ? 1:0;
        if(v.Length==2){
            int i=BitOperations.PopCount(x), j=BitOperations.PopCount(y), k=BitOperations.PopCount(z);
            if(i+j+k==n) return Choose(n,i)*Choose(n-i,j);
        }
        var chars=new char[2*v.Length-1]; chars[0]=(char)n;
        for(int j=1;j<v.Length;j++){
            int delta=v[j]-v[0]; chars[2*j-1]=(char)(delta&65535); chars[2*j]=(char)(delta>>16);
        }
        string key=new string(chars);
        if(memo.TryGetValue(key,out var known)) return known;
        long sum=0;
        checked{
            foreach(var b in Star(v[0])){
                ulong xx=x^b.cut[0], yy=y^b.cut[1], zz=z^b.cut[2];
                int budget=n-BitOperations.PopCount(xx)-BitOperations.PopCount(yy)-BitOperations.PopCount(zz);
                if(b.first>budget) continue;
                var next=Update(v,b.sites);
                for(int k=b.first;k<=budget;k+=2) if(local[k,b.mask]!=0)
                    sum+=local[k,b.mask]*Value(next,n-k,xx,yy,zz);
            }
        }
        if(memo.Count>=800000) memo.Clear();
        return memo[key]=sum;
    }
    // Scalar entry point for a fixed spatial two-point Taylor coefficient.
    public long At(int x,int y,int z,int n) {
        if(Math.Min(x,Math.Min(y,z))<0 || Math.Max(x,Math.Max(y,z))+n>31 || n>limit)
            throw new ArgumentOutOfRangeException("Position or degree outside the cache encoding");
        int length=x+y+z;
        if(length==0) return n==0 ? 1:0;
        if(length>n || (n-length)%2!=0) return 0;
        int origin=32*4096+32*64+32;
        ulong Cut(int q) => ((1UL<<q)-1)<<32;
        return Value(new[]{origin,origin+4096*x+64*y+z},n,Cut(x),Cut(y),Cut(z));
    }
    public void Print(int d,int excess) {
        // Each update changes a coordinate span by at most its Taylor cost.
        // For these bounds every span stays <=31. Differences in the
        // packed spatial index therefore decode uniquely after translation.
        if(d<=0 || excess<0 || limit!=d+excess || Math.Max(d,excess)+limit>31)
            throw new ArgumentOutOfRangeException("Requested degree exceeds the coordinate packing");
        int origin=32*4096+32*64+32;
        for(int a=0;a<=excess;a++) for(int b=0;b<=a && a+b<=excess;b++){
            var points=new[]{origin,origin+4096*d+64*a+b};
            ulong Cut(int offset) => ((1UL<<offset)-1)<<32;
            var row=new long[excess+1];
            for(int i=a+b;i<=excess;i+=2) row[i]=Value(points,d+i,Cut(d),Cut(a),Cut(b));
            Console.WriteLine(d+","+a+","+b+","+String.Join(",",row));
        }
    }
}
